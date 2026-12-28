import AdS5CFT4.Gauge.KKNonlinearTInverse
import AdS5CFT4.Moduli.TenRTWarpedMinor
import AdS5CFT4.Moduli.D3Newton
noncomputable section
namespace AdS5CFT4.Moduli.SingletTau
open Matrix Real Finset MeasureTheory
open AdS5CFT4.Gauge.KKNonAbelian
open scoped BigOperators
abbrev External:=X→ℝ
abbrev Angular:=T→ℝ

def scalarDot5(g:BMat)(p q:External):ℝ:=∑ μ:X,∑ν:X,g⁻¹ μ ν*p μ*q ν
def scalarDot10(g K:BMat)(Δ L:ℝ)(C:Matrix T X ℝ)(p q:External):ℝ:=
    ∑ μ:X,∑ν:X,(warpedBlock g K Δ L C)⁻¹ (.inl μ) (.inl ν)*p μ*q ν
lemma true_singlet_dot(g K:BMat)(hg:g.det≠0){Δ:ℝ}(hp:0<Δ)(hK:K.det=Δ){L:ℝ}(lp:0<L)
   (C:Matrix T X ℝ)(p q:External):
  scalarDot10 g K Δ L C p q=(sqrt Δ)⁻¹*scalarDot5 g p q:=by
  unfold scalarDot10 scalarDot5
  simp_rw [actual_external_inverse_block g K hg hp hK lp C]
  simp only [mul_sum]
  apply sum_congr rfl;intro μ _;apply sum_congr rfl;intro ν _;ring

def tauKin5(g:BMat)(φ:ℝ)(p q:External):ℝ:=
  (scalarDot5 g p p+exp (2*φ)*scalarDot5 g q q)/2
def tauDensity(g K:BMat)(Δ L:ℝ)(C:Matrix T X ℝ)(φ:ℝ)(p q:External):ℝ:=
  sqrt |(warpedBlock g K Δ L C).det| *(scalarDot10 g K Δ L C p p+exp (2*φ)*scalarDot10 g K Δ L C q q)/2

theorem true_tau_density(g K:BMat)(hg:g.det≠0){Δ:ℝ}(hp:0<Δ)(hK:K.det=Δ){L:ℝ}(lp:0<L)
   (C:Matrix T X ℝ)(φ:ℝ)(p q:External):
   tauDensity g K Δ L C φ p q=L^5*sqrt |g.det| *tauKin5 g φ p q:=by
  unfold tauDensity tauKin5
  rw [actual_warped_block_volume g K hp hK lp C,true_singlet_dot g K hg hp hK lp C p p,
     true_singlet_dot g K hg hp hK lp C q q]
  field_simp [(sqrt_pos.mpr hp).ne'] <;>ring

theorem actual_nonround_tau (g:BMat)(hg:g.det≠0)
  (Ts O:Matrix (Fin (5+1)) (Fin (5+1)) ℝ)(ht:Ts.det=1)(ho:Oᵀ*O=1)
  (pos:∀v:Fin (5+1)→ℝ,v≠0→0<TenRT.Warped.pair Ts v v)
  {L:ℝ}(lp:0<L)(C:Matrix T X ℝ)(φ:ℝ)(p q:External):
  tauDensity g (TenRT.Warped.fiber Ts O) (TenRT.Warped.delta Ts O) L C φ p q=
      L^5*sqrt |g.det| *tauKin5 g φ p q:=
  true_tau_density g _ hg (TenRT.Warped.delta_positive Ts O pos ho) (TenRT.Warped.fiber_det Ts O ht ho) lp C φ p q

theorem actual_tau_angular_action {L G10 G5:ℝ}(lp:0<L)(gp:0<G10)(g5p:0<G5)
  (red:EHZeroModeMatches L G10 G5)(g:BMat)(hg:g.det≠0)
  (K:FiveSphere→BMat)(Δ:FiveSphere→ℝ)(C:FiveSphere→Matrix T X ℝ)
  (hp:∀ω,0<Δ ω)(hK:∀ω,(K ω).det=Δ ω)(φ:ℝ)(p q:External):
  (∫ ω:FiveSphere,tauDensity g (K ω) (Δ ω) L (C ω) φ p q/(16*π*G10) ∂sphereMeasure)=
       sqrt |g.det| *tauKin5 g φ p q/(16*π*G5):=by
  have E:(fun ω:FiveSphere=>tauDensity g (K ω) (Δ ω) L (C ω) φ p q/(16*π*G10))=
      fun _=>L^5*sqrt |g.det| *tauKin5 g φ p q/(16*π*G10):=by
    funext ω;rw [true_tau_density g (K ω) hg (hp ω) (hK ω) lp (C ω)]
  rw [E,integral_const,smul_eq_mul,fiveSphere_area,(EHZeroMode_iff_newton lp gp g5p).mp red]
  field_simp [lp.ne',gp.ne',pi_ne_zero] <;>ring

lemma zero_internal_inverse(g K:BMat)(hg:g.det≠0){Δ:ℝ}(hp:0<Δ)(hK:K.det=Δ){L:ℝ}(lp:0<L)(i:T)(μ:X):
   (warpedBlock g K Δ L 0)⁻¹ (.inr i) (.inl μ)=0:=by
  rw [actual_warped_block_inverse g K hg hp hK lp 0]
  have Z:triangularInverse (0:Matrix T X ℝ)=1:=by simp [triangularInverse,triangular,Matrix.fromBlocks_one]
  rw [Z,one_mul,transpose_one,mul_one]
  rfl

def shiftCoord {ι:Type*}[DecidableEq ι](x:ι→ℝ)(i:ι)(t:ℝ):ι→ℝ:=fun j=>x j+(if j=i then t else 0)
def pfield(f:External→ℝ)(x:External)(μ:X):ℝ:=deriv (fun t=>f (shiftCoord x μ t)) 0
def flux5(g:External→BMat)(f:External→ℝ)(x:External)(μ:X):ℝ:=
  sqrt |(g x).det| *∑ν:X,(g x)⁻¹ μ ν*pfield f x ν
/-- rho is fixed round angular coordinate density, converting actual
orthonormal tangent density to chart measure at zero connection. -/
def flux10(g:External→BMat)(K:External→Angular→BMat)(Δ:External→Angular→ℝ)
   (rho:Angular→ℝ)(L:ℝ)(f:External→ℝ)(x:External)(y:Angular)(i:Total):ℝ:=
  let G:=warpedBlock (g x) (K x y) (Δ x y) L 0
  rho y*sqrt |G.det| *(∑ν:X,G⁻¹ i (.inl ν)*pfield f x ν)
lemma actual_flux_external(g:External→BMat)(K:External→Angular→BMat)(Δ:External→Angular→ℝ)
   (rho:Angular→ℝ){L:ℝ}(lp:0<L)(f:External→ℝ)(x:External)(y:Angular)(μ:X)
   (hg:(g x).det≠0)(hp:0<Δ x y)(hK:(K x y).det=Δ x y):
  flux10 g K Δ rho L f x y (.inl μ)=rho y*L^5*flux5 g f x μ:=by
  unfold flux10 flux5
  dsimp only
  rw [actual_warped_block_volume (g x) (K x y) hp hK lp 0]
  simp_rw [actual_external_inverse_block (g x) (K x y) hg hp hK lp 0]
  have E:(∑ν:X,(sqrt (Δ x y))⁻¹*(g x)⁻¹ μ ν*pfield f x ν)=
      (sqrt (Δ x y))⁻¹*∑ν:X,(g x)⁻¹ μ ν*pfield f x ν:=by
    rw [mul_sum];apply sum_congr rfl;intro ν _;ring
  rw [E]
  field_simp [(sqrt_pos.mpr hp).ne'] <;>ring
lemma actual_flux_internal(g:External→BMat)(K:External→Angular→BMat)(Δ:External→Angular→ℝ)
   (rho:Angular→ℝ){L:ℝ}(lp:0<L)(f:External→ℝ)(x:External)(y:Angular)(i:T)
   (hg:(g x).det≠0)(hp:0<Δ x y)(hK:(K x y).det=Δ x y):flux10 g K Δ rho L f x y (.inr i)=0:=by
  unfold flux10;dsimp only
  simp_rw [zero_internal_inverse (g x) (K x y) hg hp hK lp i]
  simp

def lap5(g:External→BMat)(f:External→ℝ)(x:External):ℝ:=
  (∑ μ:X,deriv (fun t=>flux5 g f (shiftCoord x μ t) μ) 0)/sqrt |(g x).det|
def lap10(g:External→BMat)(K:External→Angular→BMat)(Δ:External→Angular→ℝ)(rho:Angular→ℝ)(L:ℝ)
    (f:External→ℝ)(x:External)(y:Angular):ℝ:=
  ((∑μ:X,deriv (fun t=>flux10 g K Δ rho L f (shiftCoord x μ t) y (.inl μ)) 0)+
   ∑i:T,deriv (fun t=>flux10 g K Δ rho L f x (shiftCoord y i t) (.inr i)) 0)/
   (rho y*sqrt |(warpedBlock (g x) (K x y) (Δ x y) L 0).det|)

theorem actual_nonround_singlet_KG (g:External→BMat)(K:External→Angular→BMat)(Δ:External→Angular→ℝ)
   (rho:Angular→ℝ){L:ℝ}(lp:0<L)(f:External→ℝ)(x:External)(y:Angular)(rhoP:0<rho y)
   (hg:∀x,(g x).det≠0)(hp:∀x y,0<Δ x y)(hK:∀x y,(K x y).det=Δ x y):
   lap10 g K Δ rho L f x y=(sqrt (Δ x y))⁻¹*lap5 g f x:=by
  have E(μ:X):(fun t=>flux10 g K Δ rho L f (shiftCoord x μ t) y (.inl μ))=
      fun t=>rho y*L^5*flux5 g f (shiftCoord x μ t) μ:=by
    funext t;exact actual_flux_external g K Δ rho lp f _ y μ (hg _) (hp _ _) (hK _ _)
  have I(i:T):(fun t=>flux10 g K Δ rho L f x (shiftCoord y i t) (.inr i))=fun _=>0:=by
    funext t;exact actual_flux_internal g K Δ rho lp f x _ i (hg _) (hp _ _) (hK _ _)
  unfold lap10 lap5
  simp_rw [E,I,deriv_const_mul_field,deriv_const]
  simp only [sum_const_zero,add_zero,←mul_sum]
  rw [actual_warped_block_volume (g x) (K x y) (hp x y) (hK x y) lp 0]
  have absSqrtPos (d:ℝ) (hn:d≠0):0<Real.sqrt |d|:=Real.sqrt_pos.mpr (abs_pos.mpr hn)
  have gp:=absSqrtPos ((g x).det) (hg x)
  have alg (a b c d z:ℝ)(ha:a≠0)(hb:b≠0)(hc:c≠0)(hd:d≠0): a*b*z/(a*(b*c*d))=c⁻¹*(z/d) := by field_simp [ha,hb,hc,hd] <;> ring
  exact alg _ _ _ _ _ rhoP.ne' (pow_ne_zero _ lp.ne') (sqrt_pos.mpr (hp x y)).ne' gp.ne'
#print axioms actual_nonround_tau
#print axioms actual_tau_angular_action
#print axioms actual_nonround_singlet_KG
end AdS5CFT4.Moduli.SingletTau
