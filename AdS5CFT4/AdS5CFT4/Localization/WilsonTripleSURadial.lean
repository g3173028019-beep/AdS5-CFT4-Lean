import AdS5CFT4.Localization.MassRadius
import AdS5CFT4.Localization.AnnularCenterGaussian
import AdS5CFT4.Localization.WilsonTripleTest
/-! Independent genuine trace-free radial moments from the actual
full Weyl radial moments and the whole Gaussian center factor.
No polynomial matrix-loop closure or independent eigenvalues
assumed. Gives the selected third cumulant needed for SU Wilson. -/
noncomputable section
open Real MeasureTheory Finset
namespace AdS5CFT4.Localization.WilsonTriple
open AnnularCenter MassRadius

def Q{N:ℕ}(x:cartan N):ℝ:=R (traceFree x)
def qMoment(N k:ℕ):ℝ:=avg N (fun x↦(Q x)^k)
def fullMoment(N k:ℕ):ℝ:=avg N (fun x↦(R x)^k)
def dimSU(N:ℕ):ℝ:=(N:ℝ)^2-1

theorem radial_split{N:ℕ}(H:0<N)(x:cartan N):
    R x=(center x)^2+Q x:=by
  let S:=∑i:Fin N,x i
  have N0:(N:ℝ)≠0:=by exact_mod_cast H.ne'
  have K:sqrt (N:ℝ)≠0:=(sqrt_pos.2 (by positivity)).ne'
  unfold Q R
  rw [center_read]
  change (∑i:Fin N,(x i)^2)=((sqrt (N:ℝ))⁻¹*S)^2+∑i:Fin N,(x i-S/N)^2
  have A(i:Fin N):(x i-S/N)^2=(x i)^2+(-2*S/N)*x i+(S/N)^2:=by ring
  simp_rw [A,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (∑i:Fin N,(x i)^2)=((sqrt (N:ℝ))⁻¹*S)^2+((∑i:Fin N,(x i)^2)+(-2*S/N)*S+N*(S/N)^2)
  rw [mul_pow,inv_pow,sq_sqrt (by positivity)]
  field_simp [N0]
  <;>ring

lemma step_pos(k:ℕ){z:ℝ}(Z:0<z):0<step k z:=by
  induction k generalizing z with
  | zero=>simp [step]
  | succ k IH=>exact mul_pos Z (IH (by positivity))
theorem R_integrable{N:ℕ}(H:0<N)(k:ℕ):
    Integrable (fun x:cartan N↦(R x)^k) (weylMeasure N):=by
  apply Integrable.of_integral_ne_zero
  rw [radial_integral]
  exact (mul_pos (step_pos k (by positivity)) (partition_pos N)).ne'
lemma Q_nn{N:ℕ}(x:cartan N):0≤Q x:=by unfold Q R;positivity
theorem mixed_radial_int{N:ℕ}(H:0<N)(k l:ℕ):
    Integrable (fun x:cartan N↦((center x)^2)^k*(Q x)^l) (weylMeasure N):=by
  apply (R_integrable H (k+l)).mono' (by
    apply Continuous.aestronglyMeasurable
    unfold Q R center DGWGapGaussian.lin AnnularCenter.a traceFree
    fun_prop)
  filter_upwards with x
  have Q0:=Q_nn x
  have A:Q x≤R x:=by linarith [radial_split H x,sq_nonneg (center x)]
  have B:(center x)^2≤R x:=by linarith [radial_split H x]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) B _) (pow_le_pow_left₀ Q0 A _) (pow_nonneg Q0 _)
    (pow_nonneg ((sq_nonneg (center x)).trans B) _)
theorem Q_int{N:ℕ}(H:0<N)(k:ℕ):
    Integrable (fun x:cartan N↦(Q x)^k) (weylMeasure N):=by simpa using mixed_radial_int H 0 k

lemma center_four:moment 4=3:=by
  have H:=tiltedMoment_recurrence 2 0
  have E:tiltedMoment 2 0=1:=by simpa using tiltedMoment_recurrence 0 0
  rw [E] at H
  norm_num [moment,tiltedMoment] at H ⊢
  exact H
lemma center_six:moment 6=15:=by
  have H:=tiltedMoment_recurrence 4 0
  have E:tiltedMoment 4 0=3:=by simpa [moment,tiltedMoment] using center_four
  rw [E] at H
  norm_num [moment,tiltedMoment] at H ⊢
  exact H

lemma center_scaled{N:ℕ}(H:0<N)(k l:ℕ):
    avg N (fun x↦((center x)^2)^k*(Q x)^l)=moment (2*k)*qMoment N l:=by
  unfold qMoment avg
  simp_rw [←pow_mul]
  have T:=actual_center_factor H (fun x↦(R x)^l) (by unfold R;fun_prop) (2*k)
  unfold Q
  rw [T]
  ring
theorem full_radial{N:ℕ}(H:0<N)(k:ℕ):fullMoment N k=step k ((N:ℝ)^2):=by
  unfold fullMoment avg
  rw [radial_integral,mul_div_cancel_right₀ _ (partition_pos N).ne']

theorem qMoment_zero(N:ℕ):qMoment N 0=1:=by
  unfold qMoment avg
  simp only [pow_zero]
  rw [MassLinear.measure_one,div_self (partition_pos N).ne']

theorem actual_radial_binomial{N:ℕ}(H:0<N)(k:ℕ):
    fullMoment N k=∑j∈range (k+1),(k.choose j:ℝ)*moment (2*j)*qMoment N (k-j):=by
  unfold fullMoment avg
  have E(x:cartan N):(R x)^k=∑j∈range (k+1),(k.choose j:ℝ)*(((center x)^2)^j*(Q x)^(k-j)):=by
    rw [radial_split H x,add_pow]
    apply sum_congr rfl
    intro j J
    ring
  simp_rw [E]
  rw [integral_finsetSum _ (fun j _↦(mixed_radial_int H j (k-j)).const_mul _),sum_div]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul,mul_div_assoc]
  change (k.choose j:ℝ)*avg N (fun x↦((center x)^2)^j*(Q x)^(k-j))=_
  rw [center_scaled H]
  ring

theorem actual_q_cumulant_moments{N:ℕ}(H:0<N):
    qMoment N 1=dimSU N ∧ qMoment N 2=dimSU N*(dimSU N+2) ∧
    qMoment N 3=dimSU N*(dimSU N+2)*(dimSU N+4):=by
  have A:=actual_radial_binomial H 1
  have B:=actual_radial_binomial H 2
  have D:=actual_radial_binomial H 3
  rw [full_radial H] at A B D
  norm_num [step,sum_range_succ,qMoment_zero,moment_zero,moment_two,center_four,center_six] at A B D
  unfold dimSU
  constructor
  · linarith [A]
  · constructor <;> nlinarith only [A,B,D]

theorem measured_Q_cumulant{N:ℕ}(H:0<N):
    qMoment N 3-3*qMoment N 2*qMoment N 1+2*(qMoment N 1)^3=8*dimSU N:=by
  obtain ⟨A,B,C⟩:=actual_q_cumulant_moments H
  rw [A,B,C]
  ring
#print axioms actual_radial_binomial
#print axioms measured_Q_cumulant
end AdS5CFT4.Localization.WilsonTriple
