import AdS5CFT4.Moduli.CoulombBlockDerivative
/-! Original gauge-fixed quadratic block operators for W fields.
Internal covariant directions are matrix differences, not numerical
masses unless both Higgs blocks are central. -/
namespace AdS5CFT4.Moduli.CoulombBlock
open Gauge Matrix Finset
open scoped BigOperators
variable {R:Type*}[CommRing R]{N M:ℕ}

theorem od_zero(e:Fin N⊕Fin M≃Fin (N+M)):
    od e (0:Rect N M R) (0:Rect M N R)=0:=by
  unfold od
  rw [show Matrix.fromBlocks (0:Colour N R) (0:Rect N M R) (0:Rect M N R) (0:Colour M R) =0 by
    ext a b;cases a <;>cases b <;>rfl,map_zero]

theorem od_sum{ι:Type*}(s:Finset ι)(e:Fin N⊕Fin M≃Fin (N+M))(Z:ι→Rect N M R)(W:ι→Rect M N R):
    (∑i∈s,od e (Z i) (W i))=od e (∑i∈s,Z i) (∑i∈s,W i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [od_zero]
  | @insert i s h ih=>simp only [sum_insert h,ih,rects_add]

def projectUpper (e:Fin N⊕Fin M≃Fin (N+M))(X:Colour (N+M) R):Rect N M R:=
    fun a b=>(lift e).symm X (.inl a) (.inr b)
theorem actual_upper(e:Fin N⊕Fin M≃Fin (N+M))(Z:Rect N M R)(W:Rect M N R):projectUpper e (od e Z W)=Z:=by
  unfold projectUpper od
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem rectangular_commutator(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)
    (i j:Label)(Z:Rect N M R):
    rectCoupled p A B i (rectCoupled p A B j Z)-rectCoupled p A B j (rectCoupled p A B i Z)=
      rectAdj (tensor p A i j) (tensor p B i j) Z:=by
  have H:=coupled_commutator p (light e A B) i j (od e Z (0:Rect M N R))
  rw [literal_bifundamental,literal_bifundamental,literal_bifundamental,literal_bifundamental,rects_sub,
    literal_block_field] at H
  unfold bracket at H
  rw [bd_od,od_bd,rects_sub] at H
  simpa only [actual_upper,rectAdj] using congrArg (projectUpper e) H

def rectLap(p:Chart R)(A:Bosons N R)(B:Bosons M R)(Z:Rect N M R):Rect N M R:=
    ∑i,rectCoupled p A B i (rectCoupled p A B i Z)
def rectSpinBox(p:Chart R)(A:Bosons N R)(B:Bosons M R)(Z:Label→Rect N M R)(j:Label):Rect N M R:=
    ∑i,(rectCoupled p A B i (rectCoupled p A B i (Z j))-
      2 • rectAdj (tensor p A i j) (tensor p B i j) (Z i))

theorem actual_block_ghost(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)
    (Z:Rect N M R)(W:Rect M N R):
    fixDiv p (light e A B) (fun i=>coupled p (light e A B) i (od e Z W))=
      od e (rectLap p A B Z) (rectLap p B A W):=by
  unfold fixDiv rectLap
  simp_rw [literal_bifundamental,od_sum]

theorem actual_block_vector(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(A:Bosons N R)(B:Bosons M R)
    (Z:Label→Rect N M R)(W:Label→Rect M N R)(j:Label):
    vectorEnd p (light e A B) (heavy e Z W) j=od e (rectSpinBox p A B Z j) (rectSpinBox p B A W j):=by
  unfold vectorEnd rectSpinBox actualBox heavy bracket rectAdj
  simp only [literal_bifundamental,literal_block_field,bd_od,od_bd,rects_sub,two_smul,rects_add,od_sum]

/-- When the two scalar matrices are central, the usual numerical mass
is recovered exactly. Away from this case the original operator above
acts by potentially noncommuting left and right multiplication. -/
theorem central_charge {p:Chart R}(A:Bosons N R)(B:Bosons M R)(I:ScalarLabel)(a b:R)
    (ha:A (.inr I)=a • (1:Colour N R))(hb:B (.inr I)=b • (1:Colour M R))(Z:Rect N M R):
    rectCoupled p A B (.inr I) (rectCoupled p A B (.inr I) Z)=(a-b)^2 • Z:=by
  rw [actual_scalar_slot,actual_scalar_slot,ha,hb]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,←sub_smul,smul_smul,pow_two]
  congr 1
  ring
#print axioms rectangular_commutator
#print axioms actual_block_ghost
#print axioms actual_block_vector
#print axioms central_charge
end AdS5CFT4.Moduli.CoulombBlock
