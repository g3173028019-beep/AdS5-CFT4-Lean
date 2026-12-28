import AdS5CFT4.Moduli.CoulombBlockParity
/-! Exact classical consistent block truncation of the original
4d six-scalar Yang–Mills equations and density. It works even for
noncommuting dynamical fields within the unbroken gauge factors;
inter-block effects require actual off-block perturbations (or
quantum virtual effects), not direct classical sources. -/
namespace AdS5CFT4.Moduli.CoulombBlock
open Gauge Matrix Finset
open scoped BigOperators
variable {R:Type*}[CommRing R]{N M:ℕ}

theorem bd_zero(e:Fin N⊕Fin M≃Fin (N+M)):bd e (0:Colour N R) (0:Colour M R)=0:=by
  unfold bd
  rw [show Matrix.fromBlocks (0:Colour N R) (0:Rect N M R) (0:Rect M N R) (0:Colour M R)=0 by
    ext a b;cases a <;>cases b <;>rfl,map_zero]
theorem bd_smul(e:Fin N⊕Fin M≃Fin (N+M))(c:R)(A:Colour N R)(B:Colour M R):
    c • bd e A B=bd e (c • A) (c • B):=by
  ext a b
  unfold bd lift
  change c*fromBlocks A 0 0 B (e.symm a) (e.symm b)=fromBlocks (c • A) 0 0 (c • B) (e.symm a) (e.symm b)
  cases e.symm a <;>cases e.symm b <;>simp [fromBlocks,Matrix.smul_apply,smul_eq_mul]
theorem bd_sum{ι:Type*}(s:Finset ι)(e:Fin N⊕Fin M≃Fin (N+M))(A:ι→Colour N R)(B:ι→Colour M R):
    (∑i∈s,bd e (A i) (B i))=bd e (∑i∈s,A i) (∑i∈s,B i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [bd_zero]
  | @insert i s h ih=>simp only [sum_insert h,ih,blocks_add]

theorem coupled_block_diagonal(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)
    (i:Label)(X:Colour N R)(Y:Colour M R):
    coupled p (light e A B) i (bd e X Y)=bd e (coupled p A i X) (coupled p B i Y):=by
  unfold coupled light bracket
  rw [slotD_bd,bd_bd,bd_bd,blocks_sub,blocks_add]

theorem actual_block_euler(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)
    (w:Label→R)(j:Label):euler p w (light e A B) j=bd e (euler p w A j) (euler p w B j):=by
  unfold euler
  simp_rw [literal_block_field,coupled_block_diagonal,bd_smul,bd_sum]

theorem trace_bd(e:Fin N⊕Fin M≃Fin (N+M))(A:Colour N R)(B:Colour M R):(bd e A B).trace=A.trace+B.trace:=by
  rw [bd,trace_lift,Matrix.trace_fromBlocks]
theorem pair_bd(e:Fin N⊕Fin M≃Fin (N+M))(A A':Colour N R)(B B':Colour M R):
    pair (bd e A B) (bd e A' B')=pair A A'+pair B B':=by
  rw [pair,bd_bd,trace_bd]
  rfl

theorem literal_block_action(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)
    (k:R)(w:Label→R):density p k w (light e A B)=density p k w A+density p k w B:=by
  simp_rw [density,literal_block_field,pair_bd,mul_add,Finset.sum_add_distrib]
  ring
/-- The original coupled scalar and gauge equations admit the exact
truncation to the two separately evolving finite-color factors. -/
theorem block_dynamics(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)(w:Label→R)
    (ha:∀j,euler p w A j=0)(hb:∀j,euler p w B j=0):∀j,euler p w (light e A B) j=0:=by
  intro j;rw [actual_block_euler,ha,hb,bd_zero]
#print axioms actual_block_euler
#print axioms literal_block_action
#print axioms block_dynamics
end AdS5CFT4.Moduli.CoulombBlock
