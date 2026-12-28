import AdS5CFT4.Moduli.D3InternalWilsonWeakIntegral
import AdS5CFT4.Moduli.D3InternalWilsonNearBPS
import AdS5CFT4.Perturbative.CuspColor

/-! Weak counterpart to the actual strong classical internal-angle
string result. Input: canonical free Euclidean N=4 gauge and six-scalar
propagators; Wilson coupling i g A_mu dx^mu + g |dx| n^I Phi_I.
Crossed contractions of the two anti-parallel long segments give the
first interaction coefficient, not an all-orders Wilson loop. The
finite SU(N) color inverse is the real previous CuspColor proof, not
an independently supplied C_F. -/
noncomputable section
namespace AdS5CFT4.Moduli.InternalWilson.Weak
open Real Matrix Set Filter MeasureTheory Causal
open scoped Interval BigOperators Topology
open AdS5CFT4.Perturbative.NullCusp (M sand Cf fundamental_color)

def dot4 (v w : FourTangent) : ℝ := ∑ i,v i*w i
def line1 (t : ℝ) : FourTangent := ![t,0,0,0]
def line2 (d s : ℝ) : FourTangent := ![s,d,0,0]
def tangent1 : FourTangent := ![1,0,0,0]
def tangent2 : FourTangent := ![-1,0,0,0]

theorem actual_tangent1 (t : ℝ) : HasDerivAt line1 tangent1 t := by
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i
  · simpa [line1,tangent1] using! hasDerivAt_id t
  all_goals simpa [line1,tangent1] using (hasDerivAt_const t (0:ℝ))

theorem actual_tangent2 (d T u : ℝ) : HasDerivAt (fun x ↦ line2 d (T-x)) tangent2 u := by
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i
  · simpa [line2,tangent2] using! (hasDerivAt_const u T).fun_sub (hasDerivAt_id u)
  · simpa [line2,tangent2] using (hasDerivAt_const u d)
  all_goals simpa [line2,tangent2] using (hasDerivAt_const u (0:ℝ))

theorem boundary_geometry (d t s : ℝ) :
    dot4 tangent1 tangent1=1 ∧ dot4 tangent2 tangent2=1 ∧ dot4 tangent1 tangent2= -1 ∧
    dot4 (line1 t-line2 d s) (line1 t-line2 d s)=(t-s)^2+d^2 := by
  simp [dot4,tangent1,tangent2,line1,line2,Fin.sum_univ_four,Pi.sub_apply]
  ring

def polarization(B:OrthoPair)(θ:ℝ):D3Transverse := (greatCircle B 1 θ).val

theorem polarization_overlap (B : OrthoPair) (θ : ℝ) :
    inner ℝ (polarization B 0) (polarization B θ) = cos θ := by
  simp [polarization,greatCircle,OrthoPair.combine,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,B.n₀,B.orth]

def measuredColor (N : ℕ) : ℝ := (sand (1:M N)).trace/N

theorem measuredColor_eq {N : ℕ} (hn : 0 < N) : measuredColor N=Cf N := by
  unfold measuredColor
  rw [fundamental_color hn]
  simp [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  field_simp

/-- Free scalar and vector contraction with the correct opposite-line
orientation. The i from the gauge vertex produces the minus dot,
while real scalar coupling has the plus S5 overlap. -/
def crossVertex (B : OrthoPair) (θ : ℝ) : ℝ :=
  -dot4 tangent1 tangent2+
  sqrt (dot4 tangent1 tangent1)*sqrt (dot4 tangent2 tangent2)*
    inner ℝ (polarization B 0) (polarization B θ)

theorem actual_crossVertex (B : OrthoPair) (θ : ℝ) :
    crossVertex B θ=1+cos θ := by
  obtain ⟨H,J,K,_⟩:=boundary_geometry 0 0 0
  simp [crossVertex,H,J,K,polarization_overlap]

def crossDensity (B : OrthoPair) (N : ℕ) (g2 θ d t s : ℝ) : ℝ :=
  (g2*measuredColor N/(4*Real.pi^2))*crossVertex B θ /
    dot4 (line1 t-line2 d s) (line1 t-line2 d s)

theorem original_crossDensity (B : OrthoPair) {N : ℕ} (hn : 0 < N) (g2 θ d t s : ℝ) :
    crossDensity B N g2 θ d t s =
      (g2*Cf N*(1+cos θ)/(4*Real.pi^2))*timeKernel d t s := by
  rw [crossDensity,measuredColor_eq hn,actual_crossVertex,(boundary_geometry d t s).2.2.2]
  unfold timeKernel
  ring

def firstPotentialCut (B : OrthoPair) (N : ℕ) (g2 θ d T : ℝ) : ℝ :=
  -(∫ t in (0:ℝ)..T,∫ s in (0:ℝ)..T,crossDensity B N g2 θ d t s)/T

def weakPotential (N : ℕ) (g2 θ d : ℝ) : ℝ :=
  -g2*Cf N*(1+cos θ)/(4*Real.pi*d)

theorem actual_weak_potential (B : OrthoPair) {N : ℕ} (hn : 0 < N)
    (g2 θ : ℝ) {d : ℝ} (dp : 0 < d) :
    Tendsto (firstPotentialCut B N g2 θ d) atTop (𝓝 (weakPotential N g2 θ d)) := by
  have H := (long_timeExchange dp).const_mul (-g2*Cf N*(1+cos θ)/(4*Real.pi^2))
  have E : (-g2*Cf N*(1+cos θ)/(4*Real.pi^2))*(Real.pi/d)=weakPotential N g2 θ d := by
    unfold weakPotential;field_simp [Real.pi_ne_zero,dp.ne']
  rw [E] at H
  apply H.congr'
  filter_upwards [] with T
  unfold firstPotentialCut
  simp_rw [original_crossDensity B hn,intervalIntegral.integral_const_mul]
  unfold timeExchange
  ring

/-- Pole-free weak coefficient. Departure δ=π−θ. Exact sin identity and
sinc limit yield quadratic, not the independently measured large-λ
classical 3/2 exponent. -/
theorem weak_angular_quadratic (N : ℕ) (g2 : ℝ) {d : ℝ} (dp : 0 < d) :
    Tendsto (fun δ ↦ weakPotential N g2 (Real.pi-δ) d/δ^2) (𝓝[>] 0)
      (𝓝 (-g2*Cf N/(8*Real.pi*d))) := by
  have H : Tendsto (fun δ : ℝ ↦ δ/2) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_id.div_const (2:ℝ)).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
    · filter_upwards [self_mem_nhdsWithin] with δ (h:0<δ)
      exact (div_pos h (by norm_num)).ne'
  have K:=((Real.tendsto_sin_div_nhdsNE_zero.comp H).pow 2).const_mul (-g2*Cf N/(8*Real.pi*d))
  have E : -g2*Cf N/(8*Real.pi*d)*1^2 = -g2*Cf N/(8*Real.pi*d) := by ring
  rw [E] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with δ (hp:0<δ)
  unfold weakPotential
  have C : cos δ=1-2*sin (δ/2)^2 := by
    have R:=cos_two_mul (δ/2)
    rw [show 2*(δ/2)=δ by ring] at R
    nlinarith [sin_sq_add_cos_sq (δ/2)]
  rw [cos_pi_sub,C]
  simp only [Function.comp_apply]
  field_simp [Real.pi_ne_zero, dp.ne', hp.ne',(show δ/2≠0 from (div_pos hp (by norm_num)).ne')]
  <;> ring

#print axioms measuredColor_eq
#print axioms actual_crossVertex
#print axioms actual_weak_potential
#print axioms weak_angular_quadratic
end AdS5CFT4.Moduli.InternalWilson.Weak
