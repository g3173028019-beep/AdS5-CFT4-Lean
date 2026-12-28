import AdS5CFT4.Localization.WallGaussianLimit
import AdS5CFT4.Localization.WallObservable
/-! # Genuine 4d hemisphere gluing by the finite-rank T[SU(N)] wall
The Dirichlet HS⁴ wave in the chosen real Cartan normalization is
the rational/hyperbolic Weyl ratio times exp(iπτ‖a‖²). The matrix
integrals prove its S transform including its finite-N modular
weight. The identification of these explicit integrals with a
supersymmetric hemisphere is the physical localization input; no
statement about global-form or discrete magnetic sectors is made. -/
open Real Finset Matrix MeasureTheory
open scoped Topology FourierTransform
noncomputable section
namespace AdS5CFT4.Localization.WallHemisphere
open WallCartan WallHyper WallRootLimit WallGaussianPair WallGaussianLimit WallGlue WallObservable
def packet {n:ℕ}(s:ℂ)(x:C n):=W s x*poly x
def hemisphere {n:ℕ}(s:ℂ):C n→ℂ:=classFn (packet s)
theorem poly_det {n:ℕ}(x:C n):poly x=(vandermonde (fun i ↦(coord x i:ℂ))).det:=by
  rw [Matrix.det_vandermonde];simp_rw [←Finset.filter_lt_eq_Ioi];rfl
theorem alt_poly {n:ℕ}:Alt (poly (n:=n)):=by
  intro p x;rw [poly_det,poly_det]
  exact Matrix.det_permute p (vandermonde (fun i ↦(coord x i:ℂ)))
theorem alt_packet {n:ℕ}(s:ℂ):Alt (packet (n:=n) s):=by
  intro p x;unfold packet W;rw [(weyl p).norm_map,alt_poly p x];ring
theorem poly_bound {n:ℕ}(x:C n):‖poly x‖≤(2*‖x‖)^(n.choose 2):=by
  rw [←WallRootLimit.const (2*‖x‖) n];unfold poly rootProd;simp only [norm_prod]
  apply prod_le_prod₀ (fun _ _ ↦by positivity);intro i _
  apply prod_le_prod₀ (fun _ _ ↦norm_nonneg _);intro j _
  have H(l:Fin n):‖(coord x l:ℂ)‖≤‖x‖:=by
    rw [Complex.norm_real];exact PiLp.norm_apply_le x.val l
  exact (norm_sub_le _ _).trans (by linarith [H i,H j])
theorem packet_L1 {n:ℕ}{s:ℂ}(S:0<s.re):Integrable (packet (n:=n) s):=by
  apply (cap_I (n:=n) S).mono'
  · exact ((show Continuous (W (n:=n) s) by unfold W;fun_prop).mul cont_poly).aestronglyMeasurable
  · apply ae_of_all;intro x;unfold packet;rw [norm_mul,Wnorm]
    apply le_trans _ (gauss_bound S x);gcongr
    apply (poly_bound x).trans;gcongr
    have Q:1≤q:=by unfold q;linarith [Real.pi_gt_three]
    nlinarith [norm_nonneg x,mul_nonneg (sub_nonneg.mpr Q) (norm_nonneg x)]
theorem dimension (n:ℕ)(N:0<n):(Module.finrank ℝ (C n):ℂ)/2+(n.choose 2:ℂ)=((n:ℂ)^2-1)/2:=by
  rw [WallWeylSource.trace_dim N]
  cases n with
  |zero=>omega
  |succ n=>
    simp only [Nat.succ_sub_one];clear N
    have V:2*((n+1).choose 2)=(n+1)*n:=by
      induction n with
      |zero=>decide
      |succ n ih=>rw [Nat.choose_succ_succ,Nat.choose_one_right];nlinarith
    have Q:2*((n+1).choose 2:ℂ)=((n:ℂ)+1)*n:=by exact_mod_cast V
    push_cast;linear_combination Q/2
theorem gauss_glue {n:ℕ}{s:ℂ}(N:0<n)(A:0<s.re)(m:C n)(M:Function.Injective (coord m)):
    S (hemisphere s) m=(s⁻¹)^(((n:ℂ)^2-1)/2)*hemisphere s⁻¹ m:=by
  have J:Complex.I^(n.choose 2)*rad m*S (hemisphere s) m=reduced (packet s) m:=by
    unfold S reduced;rw [mul_div_assoc',←integral_const_mul]
    congr 1;apply integral_congr_ae;filter_upwards with x;exact WallObservable.point m x (packet s)
  rw [integral_l1 _ (packet_L1 A) (alt_packet s),←WallCartan.fourier] at J
  change _=(∫x:C n,chi x m*(W s x*poly x)) at J
  rw [polynomial A m] at J
  have R:rad m≠0:=by unfold rad;exact_mod_cast Δ_nonzero M
  have U:s≠0:=by intro E;rw [E] at A;simp at A
  have L:(Complex.I/s)^(n.choose 2)*z n s=Complex.I^(n.choose 2)*(s⁻¹)^(((n:ℂ)^2-1)/2):=by
    rw [←dimension n N,Complex.cpow_add _ _ (inv_ne_zero U),Complex.cpow_natCast]
    unfold z;rw [div_eq_mul_inv,mul_pow];ring
  rw [L] at J;unfold hemisphere classFn packet at J ⊢
  field_simp [R] at J ⊢
  linear_combination J
def coupling (τ:ℂ):= -Complex.I*τ
theorem coupling_pos {τ:ℂ}(T:0<τ.im):0<(coupling τ).re:=by simpa [coupling,Complex.mul_re] using T
theorem Sτ {n:ℕ}(N:0<n){τ:ℂ}(T:0<τ.im)(m:C n)(M:Function.Injective (coord m)):
    S (hemisphere (coupling τ)) m=((coupling τ)⁻¹)^(((n:ℂ)^2-1)/2)*hemisphere (coupling (-(τ⁻¹))) m:=by
  have E:(coupling τ)⁻¹=coupling (-(τ⁻¹)):=by simp [coupling,_root_.mul_inv_rev,Complex.inv_I,mul_comm]
  rw [gauss_glue N (coupling_pos T) m M,E]
#print axioms gauss_glue
#print axioms Sτ
end AdS5CFT4.Localization.WallHemisphere
