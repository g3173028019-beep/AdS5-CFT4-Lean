import AdS5CFT4.Localization.BPSTDictionary
import AdS5CFT4.Localization.BPSTFisherMoments
/-! # Flat-boundary one-instanton Fisher geometry
The normalized BPST action density itself defines the information metric,
independently of the AdS line element (Blau–Narain–Thompson, hep-th/0108122).
It fixes the moduli *volume shape*, not the quantum collective-coordinate
prefactor, internal orientations, fermionic Jacobian or higher instantons. -/
open Real Filter Set MeasureTheory Matrix
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BPSTFisher
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.MaxwellSource
open BPSTDictionary BPSTFisherMoments
abbrev Ix:=Option (Fin 4)
def v (r : ℝ) (a x : E4) := r⁻¹ • (a-x)
def U (u:E4) : Ix→ℝ
  | none=>4*(‖u‖^2-1)/(1+‖u‖^2)
  | some i=> -8*u i/(1+‖u‖^2)
def score (r:ℝ) (a x:E4) (i:Ix):=U (v r a x) i/r
def G (r:ℝ) (a:E4) (i j:Ix):=∫x:E4,density r a x*(score r a x i*score r a x j)
theorem push {r:ℝ} (h:0<r) (a:E4) (g:E4→ℝ) :
    (∫x:E4,density r a x*g (v r a x))=∫u:E4,unitShape 4 u*g u := by
  simp_rw [(kernel h _ _).2,boundaryPeak_dilation 4 h,mul_assoc]
  unfold v
  rw [integral_const_mul,integral_sub_left_eq_self (fun y:E4 ↦unitShape 4 (r⁻¹ • y)*g (r⁻¹ • y)) volume a]
  have E:=Measure.integral_comp_inv_smul_of_nonneg volume (fun z:E4 ↦unitShape 4 z*g z) h.le
  rw [E,show Module.finrank ℝ E4=4 by simp [E4,AdS5CFT4.Protected.Witten.E]]
  simp [h.ne',smul_eq_mul]
theorem unit (u:E4):unitShape 4 u=(6/π^2)*MaxwellSource.scalar 4 u := by
  unfold unitShape kernelShape MaxwellSource.scalar;rw [div_eq_mul_inv,source_prefactor (by norm_num)]
  norm_num [Real.rpow_neg (by positivity : 0≤1+‖u‖^2),Real.rpow_ofNat];ring
private theorem unitG (i j:Ix) : (∫u:E4,unitShape 4 u*(U u i*U u j))=if i=j then 16/5 else 0 := by
  have C (u:E4) : 1+‖u‖^2≠0 := by positivity
  cases i with
  | none =>
    cases j with
    | none =>
      have E (u:E4) : unitShape 4 u*(U u none*U u none)=(96/π^2)*radial u := by
        rw [unit];unfold U radial MaxwellSource.scalar;field_simp [pi_ne_zero,C u] <;>ring
      rw [funext E,integral_const_mul,height];simp;field_simp [pi_ne_zero] <;>ring
    | some j =>
      have E (u:E4):unitShape 4 u*(U u none*U u (some j))=(-192/π^2)*mixed j u := by
        rw [unit];unfold U mixed MaxwellSource.scalar;field_simp [C u,pi_ne_zero] <;>ring
      simp_rw [E,integral_const_mul,odd,mul_zero];rfl
  | some i =>
    cases j with
    | none =>
      have E (u:E4):unitShape 4 u*(U u (some i)*U u none)=(-192/π^2)*mixed i u := by
        rw [unit];unfold U mixed MaxwellSource.scalar;field_simp [C u,pi_ne_zero] <;>ring
      simp_rw [E,integral_const_mul,odd,mul_zero];rfl
    | some j =>
      have E (u:E4):unitShape 4 u*(U u (some i)*U u (some j))=(384/π^2)*centerPair i j u := by
        rw [unit];unfold U centerPair MaxwellSource.scalar;field_simp [C u,pi_ne_zero] <;>ring
      simp_rw [E,integral_const_mul,BPSTFisherMoments.matrix];by_cases e:i=j <;>simp [e];field_simp [pi_ne_zero] <;> norm_num
theorem measured {r:ℝ} (h:0<r) (a:E4) (i j:Ix) :
    G r a i j=if i=j then 16/(5*r^2) else 0 := by
  have E (x:E4) : density r a x*(score r a x i*score r a x j)=
      (1/r^2)*(density r a x*(U (v r a x) i*U (v r a x) j)) := by unfold score;ring
  rw [G,funext E,integral_const_mul,push h a (fun u ↦ U u i*U u j),unitG]
  split_ifs <;>ring
theorem volume_shape {r:ℝ} (h:0<r) (a:E4) :
    √(Matrix.of (G r a)).det = (√(16/5:ℝ))^5/r^5 := by
  have D : Matrix.of (G r a)=Matrix.diagonal (fun _ : Ix ↦16/(5*r^2)) := by
    ext i j;rw [Matrix.of_apply,measured h,Matrix.diagonal_apply]
  rw [D,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,show Fintype.card Ix=5 by decide]
  have E : √((16/(5*r^2):ℝ)^5)=(√(16/(5*r^2):ℝ))^5 := by
    have T : 0≤(16:ℝ)/(5*r^2) := by positivity
    rw [←Real.sqrt_sq (show 0≤(√(16/(5*r^2):ℝ))^5 by positivity),←pow_mul,show 5*2=2*5 by decide,pow_mul,Real.sq_sqrt T]
  rw [E]
  have P : √(16/(5*r^2))=√(16/5:ℝ)/r := by rw [show (16:ℝ)/(5*r^2)=(16/5)/r^2 by ring,Real.sqrt_div (by norm_num),sqrt_sq h.le]
  rw [P,div_pow]
#print axioms measured
#print axioms volume_shape
end AdS5CFT4.Localization.BPSTFisher


