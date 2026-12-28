import AdS5CFT4.Localization.BoundaryFlavorDominated
import AdS5CFT4.Localization.BoundaryNeumannMeasure
/-! Bind rescaled moving-weight law to the original HS4 Cartan
integral: one rational Weyl determinant and one hyperbolic
Weyl determinant, multiplied by q groups of fundamental
3d hypermultiplet determinants (arXiv:2010.14520 Eq.5.3–5.5).
No change of physical eigenvalue domain or collision division. -/
noncomputable section
open Real Finset MeasureTheory Matrix
open scoped Classical
namespace AdS5CFT4.Localization.BoundaryFlavor
open BoundaryNeumann WallRootLimit MassRadius
def width(a:ℝ)(q:ℕ):ℝ:=a/(π*sqrt q)
theorem width_pos{a:ℝ}(A:0<a){q:ℕ}(Q:0<q):0<width a q:=by
  have H:(0:ℝ)<q:=by exact_mod_cast Q
  unfold width
  positivity
def rawMatter{N:ℕ}(q:ℕ)(x:cartan N):ℝ:=
  ∏i:Fin N,(2*cosh (π*x i))⁻¹^q
def physicalDensity{N:ℕ}(σ:ℝ)(q:ℕ)(x:cartan N):ℝ:=
  rawDensity σ (2*π) x*rawMatter q x
def physicalJ(N:ℕ)(a:ℝ)(q k:ℕ):ℝ:=∫x:cartan N,(R x)^k*physicalDensity (width a q) q x

theorem width_arg{a:ℝ}{q:ℕ}(Q:0<q)(z:ℝ):
    π*width a q*z=a*z/sqrt q:=by
  unfold width
  field_simp [Real.pi_ne_zero,show sqrt (q:ℝ)≠0 from ne_of_gt (sqrt_pos.mpr (by exact_mod_cast Q))]
theorem hyper_actual{N:ℕ}(a:ℝ){q:ℕ}(Q:0<q)(x:cartan N):
    hyper ((2*π)*width a q) x=((2*π)*width a q)^(N.choose 2)*(vandermonde x).det*roots a q x:=by
  unfold hyper
  rw [Matrix.det_vandermonde]
  simp_rw [←filter_lt_eq_Ioi]
  have E(i j:Fin N):2*sinh ((2*π*width a q)*(x j-x i)/2)=
      (2*π*width a q)*((x j-x i)*sinhc (a*(x j-x i)/sqrt q)):=by
    rw [show (2*π*width a q)*(x j-x i)/2=π*width a q*(x j-x i) by ring,
      ←width_arg Q (x j-x i),←sinhc_mul]
    ring
  simp_rw [E]
  rw [WallRootLimit.product,WallRootLimit.const,WallRootLimit.product]
  unfold roots rootProd
  simp only [filter_lt_eq_Ioi]
  ring
theorem matter_actual{N:ℕ}(a:ℝ){q:ℕ}(Q:0<q)(x:cartan N):
    rawMatter q (width a q•x)=((2:ℝ)⁻¹)^(q*N)*matter a q x:=by
  unfold rawMatter matter BoundaryMatter.flavorWeight
  simp only [Pi.smul_apply,smul_eq_mul]
  have E(i:Fin N):π*(width a q*x i)=a*x i/sqrt q:=by rw [←mul_assoc,width_arg Q]
  simp_rw [E,_root_.mul_inv_rev,mul_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
  ring

theorem density_actual{N:ℕ}{a:ℝ}(A:0<a){q:ℕ}(Q:0<q)(x:cartan N):
    physicalDensity (width a q) q (width a q•x)=
      ((width a q)^(N.choose 2)*((2*π)*width a q)^(N.choose 2)*((2:ℝ)⁻¹)^(q*N))*
      (gweight x*(weylWeight x*weight a q x)):=by
  have H:-(width a q^2*halfsq x)/(width a q)^2=-(halfsq x):=by field_simp [(width_pos A Q).ne']
  unfold physicalDensity rawDensity
  rw [halfsq_scale,det_scale,hyper_scale,hyper_actual a Q,matter_actual a Q,H]
  unfold gweight weylWeight weight
  ring
theorem radius_scale{N:ℕ}(t:ℝ)(x:cartan N):R (t•x)=t^2*R x:=by
  unfold R
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp [Pi.smul_apply,smul_eq_mul,mul_pow]
def normFactor(N:ℕ)(a:ℝ)(q:ℕ):ℝ:=
    (width a q)^N*sqrtTwoPi^N*(width a q)^(N.choose 2)*
      ((2*π)*width a q)^(N.choose 2)*((2:ℝ)⁻¹)^(q*N)
theorem factor_pos(N:ℕ){a:ℝ}(A:0<a){q:ℕ}(Q:0<q):0<normFactor N a q:=by
  unfold normFactor
  positivity [width_pos A Q,sqtpPos]
theorem true_dilation(N:ℕ){a:ℝ}(A:0<a){q:ℕ}(Q:0<q)(k:ℕ):
    physicalJ N a q k=normFactor N a q*(width a q)^(2*k)*numerator N a q k:=by
  let σ:=width a q
  have S:0<σ:=width_pos A Q
  have V:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan N))
    (fun x:cartan N↦(R x)^k*physicalDensity σ q x) (inv_nonneg.mpr S.le)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,inv_inv] at V
  have E(x:cartan N):(R (σ•x))^k*physicalDensity σ q (σ•x)=
      (σ^(2*k)*σ^(N.choose 2)*((2*π)*σ)^(N.choose 2)*((2:ℝ)⁻¹)^(q*N))*
      (gweight x*(weylWeight x*((R x)^k*weight a q x))):=by
    rw [radius_scale,density_actual A Q,mul_pow,←pow_mul]
    dsimp [σ]
    ring
  simp only [E,integral_const_mul,volumeUnit,←integral_weylMeasure] at V
  unfold physicalJ normFactor
  change (∫x:cartan N,(R x)^k*physicalDensity σ q x)=_ 
  simp only [smul_eq_mul,inv_pow] at V
  calc
    _ = σ^N*((σ^N)⁻¹*(∫x:cartan N,(R x)^k*physicalDensity σ q x)) :=by field_simp [S.ne']
    _ = _ :=by rw [←V];dsimp [σ];unfold numerator; simp only [inv_pow];ring
theorem physical_integrable(N:ℕ){a:ℝ}(A:0<a){q:ℕ}(Q:0<q)(k:ℕ):
    Integrable (fun x:cartan N↦(R x)^k*physicalDensity (width a q) q x) :=by
  let σ:=width a q
  have S:0<σ:=width_pos A Q
  have W:Measurable (weylWeight (N:=N)):=by
    simp_rw [show (weylWeight : cartan N→ℝ)=fun x↦
      (∏i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2 from funext weylWeight_differences]
    fun_prop
  have I:=numerator_integrable N a Q k
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan N↦ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp W).aemeasurable (by simp)] at I
  have K(x:cartan N):0≤weylWeight x:=by unfold weylWeight;positivity
  simp_rw [ENNReal.toReal_ofReal (K _),smul_eq_mul] at I
  have V:=volumeI _ I
  apply (integrable_comp_smul_iff volume _ S.ne').mp
  apply (V.const_mul (σ^(2*k)*σ^(N.choose 2)*((2*π)*σ)^(N.choose 2)*((2:ℝ)⁻¹)^(q*N))).congr
  filter_upwards with x
  change _=(R (σ•x))^k*physicalDensity σ q (σ•x)
  rw [radius_scale,density_actual A Q]
  simp only [mul_pow,←pow_mul]
  dsimp [σ]
  ring
#print axioms physical_integrable
#print axioms density_actual
#print axioms true_dilation
end AdS5CFT4.Localization.BoundaryFlavor
