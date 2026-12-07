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
  Stmt.whileDo (fun s ↦ s "x" > s "y")
    (Stmt.skip ;
    Stmt.assign "x" (fun s ↦ s "x" - 1))

-- 大步语义
inductive BigStep : Stmt × State → State → Prop where
  | skip (s) : BigStep (Stmt.skip, s) s
  | assign (x a s) : BigStep (Stmt.assign x a, s) (s[x ↦ a s])
  | seq (S T s t u) (hS: BigStep (S, s) t) (hT: BigStep (T, t) u)
    : BigStep (Stmt.seq S T, s) u
  | if_true (B S T s t) (hcond : B s) (hbody : BigStep (S, s) t)
    : BigStep (Stmt.ifThenElse B S T, s) t
  | if_false (B S T s t) (hcond : ¬ B s) (hbody : BigStep (T, s) t)
    : BigStep (Stmt.ifThenElse B S T, s) t
  | while_true (B S T s t u) (hcond : B s) (hbody : BigStep (S, s) t)
    (hrest : BigStep (Stmt.whileDo B T, t) u)
    : BigStep (Stmt.whileDo B S, s) u
  | while_false (B S s) (hcond : ¬ B s) : BigStep (Stmt.whileDo B S, s) s

infix:110 " ⟹ " => BigStep

partial def eval : Stmt → State → State
  | Stmt.skip, s => s
  | Stmt.assign x a, s => s[x ↦ a s]
  | S; T, s => (eval T (eval S s))
  | Stmt.ifThenElse b S T, s => if b s then eval S s else eval T s
  | Stmt.whileDo b S, s => if b s then eval (Stmt.whileDo b S) (eval S s) else s
