import LoVe.LoVelib
open LoVe

#print State

inductive Stmt : Type where
  | skip : Stmt
  | assign : String → (State → ℕ) → Stmt
  | seq : Stmt → Stmt → Stmt
  | ifThenElse : (State → Bool) → Stmt → Stmt → Stmt
  | whileDo: (State → Bool) → Stmt → Stmt

infixr:90 "; " => Stmt.seq

def sillyLoop : Stmt :=
  Stmt.whileDo (fun s => s "x" > s "y")
    (Stmt.skip ;
    Stmt.assign "x" (fun s => s "x" - 1))

-- 大步语义
inductive BigStep : Stmt × State → State → Prop where
  | skip (s) : BigStep (skip, s) s
