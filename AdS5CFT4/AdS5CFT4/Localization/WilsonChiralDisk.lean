import AdS5CFT4.Localization.WilsonDisk
/-! # Half-BPS bulk scalar vertex inserted on the circular F1 saddle
The independent physical input is the linearized KK metric for the far-field
mode s=z^J and its unit two-point normalization. The tangential trace and
cutoff worldsheet integral below are evaluated, not given as inputs. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonChiralDisk
open WilsonDisk AdS4CFT3.AnnularRT

/-- Poincaré Hessian of z^J in unit orthonormal-frame components:
D_z D_z s / g_zz = J²s, D_x D_x s / g_xx = −Js. -/
def hessianMode (J : ℕ) (p u v : Point) :=
  (p 4)^J*(-(J:ℝ)*metric p u v+((J:ℝ)^2+J)*u 4*v 4/(p 4)^2)

/-- Standard BPS scalar KK metric fluctuation,
−2J(J−1)/(J+1) s g + 4/(J+1) D D s. -/
def metricMode (J : ℕ) (p u v : Point) :=
  (-2*(J:ℝ)*(J-1)/(J+1))*(p 4)^J*metric p u v + 4/(J+1:ℝ)*hessianMode J p u v

theorem diagonal (J : ℕ) (p u v : Point) : metricMode J p u v=
    (p 4)^J*(-2*(J:ℝ)*metric p u v+4*J*u 4*v 4/(p 4)^2) := by
  unfold metricMode hessianMode
  field_simp (disch := positivity) <;> ring

/-- Two diagonal worldsheet entries are positive in the interior, where
the Gram matrix has zero off-diagonal element. The variation is an actual derivative. -/
theorem gram_variation {U V : ℝ} (u : 0<U) (v : 0<V) (A B : ℝ) :
    HasDerivAt (fun s : ℝ ↦√((U+s*A)*(V+s*B)))
      (√(U*V)*(A/U+B/V)/2) 0 := by
  have H := ((((hasDerivAt_id' (0:ℝ)).mul_const A).const_add U).mul
    (((hasDerivAt_id' (0:ℝ)).mul_const B).const_add V)).sqrt (by simpa only [Pi.mul_apply,zero_mul,add_zero] using (mul_pos u v).ne')
  apply H.congr_deriv
  simp only [Pi.mul_apply,zero_mul,add_zero,one_mul]
  have h := Real.sq_sqrt (mul_pos u v).le
  have hr : 0<√(U*V) := by positivity
  field_simp (disch := positivity)
  ring_nf
  simp only [Real.sq_sqrt (mul_pos v u).le,Real.sq_sqrt (mul_pos u v).le]
  ring

def pullbackTrace (J : ℕ) (R z θ : ℝ) : ℝ :=
  let X:=body R z θ
  let U:=tangentZ R z θ
  let V:=tangentAngle R z θ
  (metricMode J X U U/metric X U U+metricMode J X V V/metric X V V)/2

theorem in_disk (J : ℕ) {R z : ℝ} (hz : z∈Ioo (0:ℝ) R) (θ : ℝ) :
    pullbackTrace J R z θ= -2*(J:ℝ)*z^J*z^2/R^2 := by
  have a := hemi_pos hz
  have r : 0<hemisphereR R z := sqrt_pos.mpr a
  have e : (hemisphereR R z)^2=R^2-z^2 := sq_sqrt a.le
  have hR := hz.1.trans hz.2
  have gp : (-z / hemisphereR R z)^2+1≠0 := by positivity
  simp only [pullbackTrace,diagonal,body,tangentZ,tangentAngle,tangent_dot,(hemisphereR_deriv hz).deriv]
  simp [embed,cylindricalPoint,spinTangent]
  field_simp [hz.1.ne',r.ne',hR.ne',gp]
  ring_nf
  simp only [e]; ring

/-- Source with polarization u=(e1+i e2)/√2 and boundary scalar θ=e1, so
Y_J=2^(-J/2). Unit radius bulk, physical circle radius R. This strips the
common far-boundary L^(-2J). The massless metric vertex has no divergence. -/
def areaVertex (J : ℕ) (R ε : ℝ) :=
  ∫ z in ε..R, ∫ θ in (0:ℝ)..2*π,
    areaElement (body R z θ) (tangentZ R z θ) (tangentAngle R z θ)*
      (-pullbackTrace J R z θ)

theorem finite_cutoff (J : ℕ) {R ε : ℝ} (hε : 0<ε) (hle : ε≤R) :
    areaVertex J R ε=(4*π*J/R)*((R^(J+1)-ε^(J+1))/(J+1:ℝ)) := by
  have Rpos := hε.trans_le hle
  have E : areaVertex J R ε=∫z in ε..R,(4*π*J/R)*z^J := by
    simp only [areaVertex,intervalIntegral.integral_of_le hle,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have H : z∈Ioo (0:ℝ) R:=⟨hε.trans hz.1,hz.2⟩
    simp only [induced_density,hemisphere_pullback H,in_disk J H,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp [H.1.ne',Rpos.ne'] <;> ring
  rw [E,intervalIntegral.integral_const_mul,integral_pow]

/-- KK bulk-boundary source normalization (given independently) for the
chosen harmonic. The F1 action/AdS-CFT tension has already been restored. -/
def coefficient (J N : ℕ) (lam R ε : ℝ) :=
  ((J+1:ℝ)*√(J*lam)/(8*π*N*J))*areaVertex J R ε

theorem primary_disk {J N : ℕ} (j : 0<J) (n : 0<N) {R : ℝ} (r : 0<R) (lam : ℝ) :
    Tendsto (coefficient J N lam R) (𝓝[>] (0:ℝ)) (𝓝 (R^J*√(J*lam)/(2*N))) := by
  have E : coefficient J N lam R =ᶠ[𝓝[>] (0:ℝ)] fun ε ↦
      ((J+1:ℝ)*√(J*lam)/(8*π*N*J))*((4*π*J/R)*((R^(J+1)-ε^(J+1))/(J+1:ℝ))) := by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds r).filter_mono nhdsWithin_le_nhds] with ε a b
    rw [coefficient,finite_cutoff J a b.le]
  have H : ContinuousAt (fun ε : ℝ ↦ ((J+1:ℝ)*√(J*lam)/(8*π*N*J))*
      ((4*π*J/R)*((R^(J+1)-ε^(J+1))/(J+1:ℝ)))) 0 := by fun_prop
  have T := H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  convert T.congr' E.symm using 1
  congr 1
  simp only [zero_pow (Nat.succ_ne_zero J),sub_zero,pow_succ]
  field_simp (disch := positivity) <;> ring

#print axioms in_disk
#print axioms primary_disk
end AdS5CFT4.Localization.WilsonChiralDisk



