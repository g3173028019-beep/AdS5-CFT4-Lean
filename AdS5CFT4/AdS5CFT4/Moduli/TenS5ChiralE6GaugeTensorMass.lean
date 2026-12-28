import AdS5CFT4.Moduli.TenS5ChiralE6GaugeTensorSlots
import AdS5CFT4.Moduli.TenS5ChiralE6GaugeHiggs
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
lemma actual_sigT_square(i:Axis):(sigT i)^2=1:=by
 have H:(xSign (activeT i))^2=1:=by obtain ⟨_,_,_,_,_,_,H,_⟩:=cert_tensor_triplet i;exact H
 unfold sigT;exact_mod_cast H
lemma actual_fu_pos(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(i:Axis):0<fU d χ i:=mul_pos (pow_pos (tp i) 2) (cosh_pos _)
lemma actual_fv_pos(d:Vec)(tp:∀i,0<d i)(i:Axis):0<fV d i:=pow_pos (tp i) 2
lemma actual_cross_square(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(i:Axis):(cGU d χ i)^2/fU d χ i=(sinh χ)^2/((pairD d i)^2*cosh χ):=by
 have Dp:0<pairD d i:=mul_pos (tp _) (tp _)
 unfold cGU fU;rw [mul_pow,div_pow,mul_pow,actual_sigT_square,one_mul]
 field_simp [(tp i).ne',Dp.ne',(cosh_pos χ).ne'] <;>ring
/-- Actual inverse lower vector/tensor block Schur complement.
Not an algebraic integration-out of dynamical twoforms: the original
first-order equations will show a differential field shift realizes
this coefficient for constant scalar values. -/
theorem actual_gaugeTensor_schur(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(i:Axis):fG d χ i-(cGU d χ i)^2/fU d χ i=1/((pairD d i)^2*cosh χ):=by
 have Dp:0<pairD d i:=mul_pos (tp _) (tp _)
 rw [actual_cross_square d tp];unfold fG
 field_simp [Dp.ne',(cosh_pos χ).ne'];nlinarith [cosh_sq_sub_sinh_sq χ]
theorem actual_gaugeTensor_schur_pos(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(i:Axis):0<fG d χ i-(cGU d χ i)^2/fU d χ i:=by
 rw [actual_gaugeTensor_schur d tp];exact one_div_pos.mpr (mul_pos (pow_pos (mul_pos (tp _) (tp _)) 2) (cosh_pos _))
/-- True topological doublet squared-mass coefficient after the
first-order tensor equations are decoupled (BHS Eq4.9/4.10). -/
lemma actual_tensor_mass_coeff(d:Vec)(χ:ℝ)(i:Axis):fU d χ i*fV d i=(tD d i)^2*cosh χ:=by unfold fU fV tD;ring
theorem actual_inside_canonical_mass(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(i:Axis):rawHiggs d χ (complementPair i)/(fG d χ i-(cGU d χ i)^2/fU d χ i)=cosh χ*(tD d (aOf (complementPair i))-tD d (bOf (complementPair i)))^2:=by
 rw [actual_gaugeTensor_schur d tp];unfold rawHiggs;rw [(cert_tensor_pair i).1];simp only [Bool.false_eq_true,if_false,one_mul]
 unfold pairD tD;field_simp [(tp _).ne',(cosh_pos χ).ne'] <;>ring
lemma actual_mixed_gauge_norm(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(g:Pair15)(hm:mixed g=true):lower d χ (.inl g) (.inl g)=1/(d (aOf g)*d (bOf g))^2:=by
 rw [actual_lower_diag,actual_Dwedge d tp,actual_gauge_support,hm];simp;field_simp [(tp _).ne'] <;>ring
theorem actual_mixed_canonical_mass(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(g:Pair15)(hm:mixed g=true):rawHiggs d χ g/lower d χ (.inl g) (.inl g)=cosh χ*((tD d (aOf g))^2+(tD d (bOf g))^2)-2*tD d (aOf g)*tD d (bOf g):=by
 rw [actual_mixed_gauge_norm d tp χ g hm];unfold rawHiggs tD;rw [hm];simp only [if_true];field_simp [(tp _).ne'] <;>ring
lemma cert_mixed_inside_counts:Fintype.card {g:Pair15//mixed g=true}=9∧Fintype.card {g:Pair15//mixed g=false}=6:=by decide
#print axioms actual_gaugeTensor_schur
#print axioms actual_gaugeTensor_schur_pos
#print axioms actual_tensor_mass_coeff
#print axioms actual_inside_canonical_mass
#print axioms actual_mixed_canonical_mass
#print axioms cert_mixed_inside_counts
end AdS5CFT4.Moduli.ChiralE6
