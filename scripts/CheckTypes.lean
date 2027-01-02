/-
Copyright 2026–2027 Chen Yanxi. Licensed under Apache-2.0.
The comparison uses the public interfaces of Lake.Check in Lean 4.35.0.
The primitive list follows Lake/CLI/Check.lean in that version.
-/
module

import LeanExport.Basic
import Lake.Check.Compare
import Lake.Check.Axioms

open Lean Lake.Check

private def primitives : Array Name :=
  "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam".splitOn " "
    |>.toArray.map String.toName

private def legal : Array Name := #[`propext, `Quot.sound, `Classical.choice]

private def loadExport (path : String) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile path .read fun handle => LeanExport.parseStream (.ofHandle handle)

private def namesFrom (path : String) : IO (Array Name) := do
  let names := (← IO.FS.lines path).map String.toName
  if names.isEmpty || names.contains .anonymous then
    throw (IO.userError s!"Invalid declaration list in {path}")
  return names

/-- Windows limits process command lines to 32767 characters. Feed the list
through a file to the same LeanExport API as the toolchain's leanexport. -/
private def exportListed (mod file : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {}
  LeanExport.dumpEnv env (some (← namesFrom file).toList)

/-- Read two exports without importing either submission. Only the named theorems
may change proof terms. All definitions used in their types must match. -/
public def main (args : List String) : IO Unit := do
  if let ["--export", mod, file] := args then
    return ← exportListed mod file
  let [source, answer, names, more] := args
    | throw (IO.userError "expected challenge, solution, target list and audit list")
  let challenge ← loadExport source
  let solution ← loadExport answer
  let targets ← namesFrom names
  let audit ← namesFrom more
  IO.ofExcept <| compareAt challenge solution (targets ++ legal) #[] primitives
  IO.ofExcept <| checkAxioms solution (targets ++ audit) #[] legal
  let illegal := (usedAxioms solution).filter (fun pair => !legal.contains pair.1)
  unless illegal.isEmpty do
    throw (IO.userError s!"Unexpected axioms {illegal.map Prod.fst}")
  IO.println s!"Lake.Check matched {targets.size} statements and checked {targets.size + audit.size} theorem dependencies."
