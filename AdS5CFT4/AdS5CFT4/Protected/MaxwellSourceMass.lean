import AdS5CFT4.Protected.BulkSourceNormalization
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! # The tensor Maxwell source kernel has unit mass in every polarization
Reflection in one axis kills off-diagonal moments; true volume-preserving
axis swaps identify the four diagonal moments. Their sum is fixed by the
two independent radial scalar integrals in dimension four. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MaxwellSource
open Real MeasureTheory Filter Set
open scoped Topology
abbrev Idx:=Fin 4
def eta (i j:Idx):ℝ:=if i=j then 1 else 0
def scalar (k:ℕ) (u:E4):ℝ:=((1+‖u‖^2)^k)⁻¹
def moment (i j:Idx) (u:E4):=u i*u j*scalar 4 u
def normC:ℝ:=3/π^2
def profile (i j:Idx) (u:E4):=normC*(eta i j*scalar 3 u-2*moment i j u)
private lemma scalar_eq (k:ℕ) (u:E4):scalar k u=kernelShape 4 (k:ℝ) u:=by
  unfold scalar kernelShape;rw [rpow_neg (by positivity),rpow_natCast]
lemma radial_mass (k:ℕ) (hk:2<(k:ℝ)):(∫ u:E4,scalar k u)=π^2/((k-1:ℝ)*(k-2:ℝ)):=by
  simp_rw [scalar_eq];exact mass_four hk
lemma scalarL1 (k:ℕ) (hk:2<(k:ℝ)):Integrable (scalar k):=by
  simp only [funext (scalar_eq k)];exact kernelShape_integrable 4 (by norm_num;exact_mod_cast hk)
lemma momentL1 (i j:Idx):Integrable (moment i j):=by
  apply (scalarL1 3 (by norm_num)).mono' (by apply Measurable.aestronglyMeasurable;unfold moment scalar;fun_prop)
  filter_upwards with u
  have hi:|u i|≤‖u‖:=PiLp.norm_apply_le u i
  have hj:|u j|≤‖u‖:=PiLp.norm_apply_le u j
  have C:0<1+‖u‖^2:=by positivity
  unfold moment scalar;rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (show 0≤((1+‖u‖^2)^4)⁻¹ by positivity)]
  have H:=mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  calc _ ≤ (1+‖u‖^2)*((1+‖u‖^2)^4)⁻¹:=mul_le_mul_of_nonneg_right (by nlinarith only [H]) (by positivity)
       _ = _ :=by field_simp [C.ne']

private def flip (i:Idx):E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.piLpCongrRight 2 fun j=>if j=i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
private def swap (i j:Idx):E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
private lemma same (f:E4→ℝ) (S:E4≃ₗᵢ[ℝ] E4):(∫ x,f (S x))=∫ x,f x:=
  S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding f

lemma offdiag {i j:Idx} (h:i≠j):(∫ x,moment i j x)=0:=by
  have E (u:E4):moment i j (flip i u)= -moment i j u:=by
    have f1:flip i u i= -u i:=by simp [flip,←PiLp.toLp_apply]
    have f2:flip i u j=u j:=by simp [flip,h.symm,←PiLp.toLp_apply]
    unfold moment scalar;rw [f1,f2,(flip i).norm_map];ring
  have H:=same (moment i j) (flip i);simp_rw [E] at H;rw [integral_neg] at H;linarith

lemma diag_eq (i j:Idx):(∫ u,moment i i u)=∫ u,moment j j u:=by
  have E (u:E4):moment i i (swap i j u)=moment j j u:=by
    have s:swap i j u i=u j:=by change u ((Equiv.swap i j).symm i)=u j;simp
    unfold moment scalar;rw [s,(swap i j).norm_map]
  have H:=same (moment i i) (swap i j);simp_rw [E] at H;exact H.symm

lemma diag_mass (i:Idx):(∫ u,moment i i u)=π^2/12:=by
  have atU (u:E4):(∑ j:Idx,moment j j u)=scalar 3 u-scalar 4 u:=by
    unfold moment;simp_rw [←Finset.sum_mul,←sq,←EuclideanSpace.real_norm_sq_eq]
    unfold scalar;field_simp [show 0<1+‖u‖^2 by positivity] <;> ring
  have P:=integral_finsetSum Finset.univ (fun (j:Idx) _=>momentL1 j j)
  simp_rw [atU] at P;rw [integral_sub (scalarL1 3 (by norm_num)) (scalarL1 4 (by norm_num)),
    radial_mass 3 (by norm_num),radial_mass 4 (by norm_num)] at P
  have E (j:Idx):(∫ u,moment j j u)=∫ u,moment i i u:=diag_eq _ _
  simp_rw [E] at P;norm_num at P;linarith

theorem tensor_source_mass (i j:Idx):(∫ u,profile i j u)=eta i j:=by
  unfold profile;rw [integral_const_mul,integral_sub ((scalarL1 3 (by norm_num)).const_mul _) ((momentL1 i j).const_mul _),integral_const_mul,integral_const_mul,radial_mass 3 (by norm_num)]
  by_cases e:i=j
  · subst j;rw [diag_mass];norm_num [eta,normC];field_simp [pi_ne_zero] <;> ring
  · rw [offdiag e];simp [eta,e]
end AdS5CFT4.Protected.Witten.MaxwellSource
#print axioms AdS5CFT4.Protected.Witten.MaxwellSource.tensor_source_mass
