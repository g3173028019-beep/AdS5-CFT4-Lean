import AdS5CFT4.Perturbative.TwistorSpuriousLimit
/-! # The actual spurious divisor and a concrete transverse twistor shift.
A physical planar factorization bracket is made from two neighbouring
pairs of twistors. At six points the complementary pair must have
opposite parity. Our deleted pair (0,2) is therefore a genuinely
spurious divisor. A literal shift of twistor 1 by twistor 0 is
transverse on the isolated divisor, because its exact cofactor slope
is the other nonzero complementary minor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Matrix Finset Filter
open scoped Topology
def twoNeighbourPairs (i j:Fin 6):Prop:=
  ∃a b:Fin 6,({a,a+1,b,b+1}:Finset (Fin 6))=(univ.erase i).erase j
theorem physical_pair_parity :
    ∀i j:Fin 6,i≠j→(twoNeighbourPairs i j↔i.val%2≠j.val%2):=by unfold twoNeighbourPairs;decide
theorem spurious02:¬twoNeighbourPairs 0 2:=by unfold twoNeighbourPairs;decide
def zShift10 (z:Six) (t:ℂ):Six:=fun i r=>z i r+(if i=1 then t*z 0 r else 0)
theorem zShift10_zero (z:Six):zShift10 z 0=z:=by
  funext i r
  simp [zShift10]
def m02 (z:Six):Matrix (Fin 4) (Fin 4) ℂ:=fiveMinor (deleted z 0) 1
def m12 (z:Six):Matrix (Fin 4) (Fin 4) ℂ:=fiveMinor (deleted z 1) 1
theorem gale02_minor (z:Six):gale z 0 2= -(m02 z).det:=by
  calc
    _=gale z 0 ((0:Fin 6).succAbove (1:Fin 5)):=rfl
    _=_:=by rw [gale_deleted];norm_num [cofactor,m02]
theorem gale12_minor (z:Six):gale z 1 2=(m12 z).det:=by
  calc
    _=gale z 1 ((1:Fin 6).succAbove (1:Fin 5)):=rfl
    _=_:=by rw [gale_deleted];norm_num [cofactor,m12]
theorem m02_shift (z:Six) (t:ℂ):
    m02 (zShift10 z t)=(m02 z).updateCol 0 ((fun r=>m02 z r 0)+t•z 0):=by
  ext r j
  fin_cases j
  · rfl
  · change z 3 r+(if (3:Fin 6)=1 then t*z 0 r else 0)=z 3 r
    simp
  · change z 4 r+(if (4:Fin 6)=1 then t*z 0 r else 0)=z 4 r
    simp
  · change z 5 r+(if (5:Fin 6)=1 then t*z 0 r else 0)=z 5 r
    simp
theorem m12_replace (z:Six):m12 z=(m02 z).updateCol 0 (z 0):=by
  ext r j
  fin_cases j <;>rfl
theorem actual_transverse_cofactor (z:Six) (t:ℂ):
    gale (zShift10 z t) 0 2=gale z 0 2-t*gale z 1 2:=by
  rw [gale02_minor,gale02_minor,gale12_minor,m02_shift,det_updateCol_add,
    updateCol_eq_self,det_updateCol_smul,←m12_replace]
  ring
theorem actual_shift10_deriv (z:Six) (t:ℂ):
    HasDerivAt (fun w=>gale (zShift10 z w) 0 2) (-gale z 1 2) t:=by
  have E:(fun w=>gale (zShift10 z w) 0 2)=fun w=>gale z 0 2-w*gale z 1 2:=
    funext (actual_transverse_cofactor z)
  rw [E]
  simpa using HasDerivAt.const_sub (gale z 0 2) ((hasDerivAt_id' t).mul_const (gale z 1 2))
theorem actual_shift10_diff (z:Six) (t:ℂ) (i:Fin 6) (a:Fin 4):
    DifferentiableAt ℂ (fun w=>zShift10 z w i a) t:=by
  by_cases I:i=1
  · simp only [zShift10,I,if_true]
    exact (differentiableAt_const _).add ((differentiableAt_id.mul_const _))
  · simp only [zShift10,I,if_false,add_zero]
    exact differentiableAt_const _
section Odd
variable {V:Type*}[AddCommGroup V][Module ℂ V]
theorem actual_isolated02_shift_residue_zero (z:Six) (Z:gale z 0 2=0) (R:isolated02 z)
    (χ:Fin 6→Fin 4→V) (r:Reader V):
    Tendsto (fun w:ℂ=>w*r (treeSix (zShift10 z w) χ)) (𝓝[≠] 0) (𝓝 0):=by
  have N:-gale z 1 2≠0:=neg_ne_zero.mpr (R 1 2 (by decide) (by decide) (by decide))
  simpa only [sub_zero,zShift10_zero] using
    actual_spurious_residue_zero (zShift10 z) 0 (-gale z 1 2) (actual_shift10_diff z 0)
      (actual_shift10_deriv z 0) N (by rw [zShift10_zero];exact Z) (by rw [zShift10_zero];exact R) χ r
end Odd
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.physical_pair_parity
#print axioms AdS5CFT4.Perturbative.Twistor.actual_isolated02_shift_residue_zero
