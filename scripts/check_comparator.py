"""Export the named statements and their dependencies, compare and replay them."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess


# Matches primitiveTargets and builtinTargets from Lake/CLI/Check.lean in v4.35.0.
BUILTINS = """Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
semiOutParam outParam""".split()


def run(args: list, cwd: Path, env: dict[str, str], expect: str = "") -> None:
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if proc.returncode or expect not in proc.stdout:
        raise SystemExit(f"Failed {Path(args[0]).name} ({proc.returncode})\n{proc.stdout[-5000:]}")
    if proc.stdout:
        print(proc.stdout.rstrip(), flush=True)


def verify(package: Path, work: Path, env: dict[str, str], tools: dict[str, Path],
           other: list[str], native_lake: bool) -> None:
    spec = json.loads((package / "comparator.json").read_text("utf-8"))
    targets = spec["theorem_names"]
    challenge, solution = work / "Challenge.export", work / "Solution.export"
    # Compile a separate checker using only the pinned toolchain's Lake libraries.
    # It reads the exported data and does not import either project module.
    check_env = dict(env, LEAN_PATH=str(Path(env["LEAN_SYSROOT"]) / "lib" / "lean"))
    checker = work / ("CheckTypes.exe" if os.name == "nt" else "CheckTypes")
    code = package.parent / "scripts" / "CheckTypes.lean"
    (work / code.name).write_bytes(code.read_bytes())
    run([tools["lean"], "-j1", "-c", "CheckTypes.c", code.name], work, check_env)
    run([tools["leanc"], "-O2", "-o", checker, "CheckTypes.c", "-lLake", "-lLeanExport"],
        work, check_env)

    def names(label: str, values: list[str]) -> Path:
        path = work / (label + ".names")
        path.write_text("".join(value + "\n" for value in values), encoding="utf-8", newline="\n")
        return path

    for name, out, supplement in (("Challenge", challenge, []), ("Solution", solution, other)):
        print(f"EXPORT {name} with dependencies", flush=True)
        constants = [*BUILTINS, *targets, *spec["permitted_axioms"], *supplement]
        args = [tools["leanexport"], name, "--", *constants]
        if os.name == "nt" and len(subprocess.list2cmdline(args)) > 32000:
            args = [checker, "--export", name, names(name, constants)]
        with out.open("xb") as stream:
            proc = subprocess.run(args, cwd=package, env=env, stdout=stream, stderr=subprocess.PIPE)
        if proc.returncode or proc.stderr or not out.stat().st_size:
            raise SystemExit(f"Could not export {name}\n{proc.stderr.decode('utf-8', 'replace')}")
    expect = (f"Lake.Check matched {len(targets)} statements and checked "
              f"{len(targets) + len(other)} theorem dependencies.")
    run([checker, challenge, solution, names("targets", targets), names("audit", other)], work, check_env, expect)
    print("REPLAY exported solution in an empty kernel environment", flush=True)
    run([tools["leanchecker"], "--from-export", solution], work, check_env,
        "Lean default kernel accepts the solution")
    if native_lake:
        run([tools["lake"], "comparator", "--config", "comparator.json",
             "--challenge-from-export", challenge, "--solution-from-export", solution],
            package, env, "Your solution is okay!")
