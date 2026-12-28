import AdS5CFT4.Localization.CharacteristicDual
import AdS5CFT4.Localization.AnnularCenterGaussian
import AdS5CFT4.Localization.MatrixStein
import Mathlib.MeasureTheory.Integral.Prod
/-! Exact common-center convolution of every measured characteristic
insertion. The nontrivial interacting Weyl density is kept in the
inner integration, not simply replaced with independent eigenvalues.
The actual normalized tracefree observable has arbitrary finite
numbers of real probes (including coinciding ones). -/
open MeasureTheory Finset Real ProbabilityTheory
noncomputable section
namespace AdS5CFT4.Localization.CharacteristicCenter
open AnnularCenter
def signedScale(N:ℕ):ℝ:=-(sqrt (N:ℝ))⁻¹
lemma scale_ne_zero{N:ℕ}(H:0<N):signedScale N≠0:=by
  unfold signedScale
  exact neg_ne_zero.mpr (inv_ne_zero (sqrt_ne_zero'.mpr (by exact_mod_cast H)))
def sourceShift{M:ℕ}(z:cartan M)(h:ℝ):cartan M:=fun a↦z a+h
def insert{N M:ℕ}(x:cartan N)(z:cartan M)(h:ℝ):ℝ:=∏i,∏a,(z a+h-x i)
def rawU(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):ℝ:=
  ∫x:cartan N,weylWeight x*insert x z h ∂gaussianCartan N
def rawSU(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):ℝ:=
  ∫x:cartan N,weylWeight x*insert (traceFree x) z h ∂gaussianCartan N
def fullU(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):ℝ:=rawU N z h/partition N
def fullSU(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):ℝ:=rawSU N z h/partition N
lemma actual_U(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):fullU N z h=Characteristic.normalizedChar N (sourceShift z h):=by
  unfold fullU rawU Characteristic.normalizedChar
  simp_rw [Characteristic.actual_source_product]
  rfl
lemma center_shift{N:ℕ}(H:0<N)(x:cartan N)(i:Fin N):traceFree x i=x i+signedScale N*center x:=by
  rw [center_read,signedScale,traceFree]
  have F:sqrt (N:ℝ)≠0:=sqrt_ne_zero'.mpr (by exact_mod_cast H)
  field_simp
  rw [sq_sqrt (Nat.cast_nonneg N)]
  ring
def joint{N:ℕ}(x:cartan N):ℝ×cartan N:=(center x,traceFree x)
lemma center_meas(N:ℕ):Measurable (center (N:=N)):=by
  rw [show center (N:=N)=fun x↦(sqrt (N:ℝ))⁻¹*∑i,x i from funext center_read]
  fun_prop
lemma relative_meas(N:ℕ):Measurable (traceFree (N:=N)):=by unfold traceFree;fun_prop
lemma joint_meas(N:ℕ):Measurable (joint (N:=N)):=
  (center_meas N).prodMk (relative_meas N)
lemma joint_law{N:ℕ}(H:0<N):
    (gaussianCartan N).map (joint (N:=N))=
      stdGaussian.prod ((gaussianCartan N).map (traceFree (N:=N))):=by
  unfold joint
  rw [(actual_independent H).map_prod_eq_prod_map_map (center_meas N).aemeasurable (relative_meas N).aemeasurable,
    center_map H]
lemma weyl_meas(N:ℕ):Measurable (weylWeight (N:=N)):=by
  rw [show weylWeight (N:=N)=fun x↦(∏ i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2 from funext weylWeight_differences]
  fun_prop
lemma insertion_integrable(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):
    Integrable (fun x:cartan N↦weylWeight x*insert x z h) (gaussianCartan N):=by
  let p:MatrixStein.Poly N:=MatrixStein.z N*∏i:Fin N,∏a:Fin M,(MvPolynomial.C (z a+h)-MvPolynomial.X i)
  apply (MatrixStein.integrableP p).congr
  exact Filter.Eventually.of_forall (fun x↦by simp [p,MatrixStein.z_eval,insert])
def kernel(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ)(p:ℝ×cartan N):ℝ:=
  weylWeight p.2*insert p.2 z (h+signedScale N*p.1)
lemma kernel_meas(N:ℕ){M:ℕ}(z:cartan M)(h:ℝ):Measurable (kernel N z h):=by
  unfold kernel insert
  exact ((weyl_meas N).comp measurable_snd).mul (by fun_prop)
lemma kernel_original{N:ℕ}(H:0<N){M:ℕ}(z:cartan M)(h:ℝ)(x:cartan N):
    kernel N z h (joint x)=weylWeight x*insert x z h:=by
  unfold kernel joint
  rw [AnnularCenter.centered_weight]
  congr 1
  unfold insert
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro a _
  change z a+(h+signedScale N*center x)-traceFree x i=z a+h-x i
  rw [center_shift H]
  ring
lemma kernel_integrable{N:ℕ}(H:0<N){M:ℕ}(z:cartan M)(h:ℝ):
    Integrable (kernel N z h) (stdGaussian.prod ((gaussianCartan N).map (traceFree (N:=N)))):=by
  rw [←joint_law H]
  rw [integrable_map_measure (kernel_meas N z h).aestronglyMeasurable (joint_meas N).aemeasurable]
  apply (insertion_integrable N z h).congr
  exact Filter.Eventually.of_forall (fun x↦(kernel_original H z h x).symm)
lemma inner_actual(N:ℕ){M:ℕ}(z:cartan M)(h c:ℝ):
    (∫y:cartan N,kernel N z h (c,y) ∂(gaussianCartan N).map (traceFree (N:=N)))=
       rawSU N z (h+signedScale N*c):=by
  rw [integral_map (relative_meas N).aemeasurable
    (show AEStronglyMeasurable (fun y:cartan N↦kernel N z h (c,y)) _ from
      ((kernel_meas N z h).comp (by fun_prop)).aestronglyMeasurable)]
  unfold rawSU kernel
  simp_rw [AnnularCenter.centered_weight]
theorem raw_center_convolution{N:ℕ}(H:0<N){M:ℕ}(z:cartan M)(h:ℝ):
    rawU N z h=∫c:ℝ,rawSU N z (h+signedScale N*c) ∂stdGaussian:=by
  unfold rawU
  calc
    _=∫x:cartan N,kernel N z h (joint x) ∂gaussianCartan N:=by simp_rw [kernel_original H]
    _=∫p:ℝ×cartan N,kernel N z h p ∂(gaussianCartan N).map (joint (N:=N)):=by
      rw [integral_map (joint_meas N).aemeasurable (kernel_meas N z h).aestronglyMeasurable]
    _=_:=by
      rw [joint_law H,integral_prod _ (kernel_integrable H z h)]
      simp_rw [inner_actual N z h]
theorem normalized_center_convolution{N:ℕ}(H:0<N){M:ℕ}(z:cartan M)(h:ℝ):
    fullU N z h=∫c:ℝ,fullSU N z (h+signedScale N*c) ∂stdGaussian:=by
  unfold fullU fullSU
  rw [raw_center_convolution H,integral_div]
#print axioms raw_center_convolution
#print axioms normalized_center_convolution
end AdS5CFT4.Localization.CharacteristicCenter
