import AdS5CFT4.SUSY.SchurMajoranaChiralGamma
/-! In the oriented AdS5 x S5 real structure, charge conjugation
of a positive-chiral IIB Killing spinor reverses BOTH reduced
Killing equation signs. The second sign is crucial: the light
dilatino harmonic is produced, not the opposite heavier branch.
This uses the actual 32x32 Majorana matrix, not componentwise
complex conjugation of a 4-spinor in an arbitrary basis. Source
for the physical G3=0 variation: Gauntlett, Martelli, Sparks,
Waldram hep-th/0510125 Eq.(2.1), (opposite chirality label convention), integrability Eq.(D.5). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
set_option backward.isDefEq.respectTransparency false
lemma oddS_left_vec(A:M)(v:V16):oddS A *ᵥ left v=(-Complex.I) • right (sK A *ᵥ v):=by
 ext p;rcases p with p|p<;>
 simp [oddS,left,right,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,smul_eq_mul,mul_assoc,←Finset.mul_sum]
theorem majorana_chiral_sphere_comm(i:Fin 5)(v:V16):
 majorana16 (sK (τ i) *ᵥ v)=sK (τ i) *ᵥ majorana16 v:=by
 have E:=Majorana_Clifford (Sum.inr i) (left v)
 change majoranaC (oddS (τ i) *ᵥ left v)=oddS (τ i) *ᵥ majoranaC (left v) at E
 rw [oddS_left_vec,majoranaC_smul,majorana_right,majorana_left,oddS_left_vec] at E
 ext j
 have H:=congrFun E (Sum.inr j)
 simp only [Pi.smul_apply,Pi.neg_apply,smul_eq_mul,right] at H
 have C:star (-Complex.I)=Complex.I:=by simp [Complex.star_def]
 rw [C] at H
 change Complex.I * -(majorana16 (sK (τ i) *ᵥ v) j) = -Complex.I * ((sK (τ i) *ᵥ majorana16 v) j) at H
 apply mul_left_cancel₀ (show (-Complex.I)≠0 from by simp)
 linear_combination H
def ccA(L:ℝ)(i:Fin 5)(v:V16):V16:=
 (-(1/(2*(L:ℂ)))) • (aK (gLower i) *ᵥ v)
def ccS(L:ℝ)(j:Fin 5)(v:V16):V16:=
 (Complex.I/(2*(L:ℂ))) • (sK (τ j) *ᵥ v)
theorem actual_conjugate_A(L:ℝ)(i:Fin 5)(v:V16):
 majorana16 ((1/(2*(L:ℂ))) • (aK (gLower i) *ᵥ v))=ccA L i (majorana16 v):=by
 have C:star (1/(2*(L:ℂ)))=1/(2*(L:ℂ)):=by simp [Complex.star_def,map_div₀,map_ofNat]
 rw [majorana16_smul,C,majorana_chiral_lower_anti,smul_neg,ccA]
 exact (neg_smul _ _).symm
theorem actual_conjugate_S(L:ℝ)(i:Fin 5)(v:V16):
 majorana16 ((-Complex.I/(2*(L:ℂ))) • (sK (τ i) *ᵥ v))=ccS L i (majorana16 v):=by
 have C:star (-Complex.I/(2*(L:ℂ)))=Complex.I/(2*(L:ℂ)):=by simp [Complex.star_def,map_div₀,map_ofNat]
 rw [majorana16_smul,C,majorana_chiral_sphere_comm,ccS]
def slashA(p:Fin 5→ℂ):M16:=∑j,p j • aK (ga j)
def lambdaImage(p:Fin 5→ℂ)(w:V16):V16:=Complex.I • (slashA p *ᵥ w)
def originalDeltaLambda(p:Fin 5→ℂ)(v:V16):V32:=
 Complex.I • (∑j,p j • (GA j *ᵥ majoranaC (left v)))
lemma right_smul_general(z:ℂ)(v:V16):right (z • v)=z • right v:=by
 ext p;rcases p with p|p<;>simp [right]
lemma right_sum_general {ι:Type*}(s:Finset ι)(v:ι→V16):
 right (∑j∈s,v j)=∑j∈s,right (v j):=by
 ext p;rcases p with p|p<;>simp [right,Finset.sum_apply]
theorem actual_delta_lambda(p:Fin 5→ℂ)(v:V16):
 originalDeltaLambda p v=right (lambdaImage p (majorana16 v)):=by
 unfold originalDeltaLambda lambdaImage slashA
 rw [majorana_left]
 simp_rw [GA,oddA_left_vec,Matrix.sum_mulVec,Matrix.smul_mulVec,right_smul_general,right_sum_general]
 simp only [right_smul_general]
#print axioms majorana_chiral_sphere_comm
#print axioms actual_conjugate_A
#print axioms actual_conjugate_S
#print axioms actual_delta_lambda
end AdS5CFT4.SUSY.IIBSpin
