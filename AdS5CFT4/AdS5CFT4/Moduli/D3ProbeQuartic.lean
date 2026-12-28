import AdS5CFT4.Moduli.D3Flux
import AdS5CFT4.Moduli.StretchedString

/-! D3 probe in a source D3 geometry, with DBI tension and RR charge
chosen equal in the BPS normalization. In static gauge g₄=h⁻¹ᐟ²η;
a physical magnetic entry s=2πα′B occupies the 12 block, or a transverse
speed s adds h¹ᐟ²s² to g₀₀. Both actual determinants are evaluated.
The flat-space nonlinear Born–Infeld piece is subtracted explicitly. -/
noncomputable section
namespace AdS5CFT4.Moduli.Probe4
open Matrix Filter Set
open scoped Topology

def tension3 (gs α : ℝ) := 1/((2*Real.pi)^3*gs*α^2)
def magneticBlock (h s : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let a := (Real.sqrt h)⁻¹
  fromBlocks !![-a,0;0,a] 0 0 !![a,s;-s,a]
def movingBlock (h s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := (Real.sqrt h)⁻¹
  diagonal ![-a+Real.sqrt h*s^2,a,a,a]

theorem actual_DBIs {h : ℝ} (hh : 0<h) (s : ℝ) :
    -(magneticBlock h s).det=(1+h*s^2)/h^2 ∧
    -(movingBlock h s).det=(1-h*s^2)/h^2 := by
  have hp := Real.sqrt_pos.mpr hh
  have hs := Real.sq_sqrt hh.le
  simp [magneticBlock,movingBlock,det_fromBlocks_zero₂₁,det_fin_two_of,det_diagonal,Fin.prod_univ_succ]
  constructor <;> field_simp [hp.ne',hh.ne'] <;> rw [←hs] <;> simp only [Real.sqrt_sq hp.le] <;> ring

def magLag (T h s : ℝ) := T*(h⁻¹-Real.sqrt (-(magneticBlock h s).det))
def velLag (T h s : ℝ) := T*(h⁻¹-Real.sqrt (-(movingBlock h s).det))

theorem lagrangians {h : ℝ} (hh : 0<h) (T s : ℝ) :
    magLag T h s=T/h*(1-Real.sqrt (1+h*s^2)) ∧
    velLag T h s=T/h*(1-Real.sqrt (1-h*s^2)) := by
  obtain ⟨m,v⟩ := actual_DBIs hh s
  simp only [magLag,velLag,m,v,Real.sqrt_div' _ (sq_nonneg h),Real.sqrt_sq hh.le]
  constructor <;> ring

/-- Analytic algebraic rationalization also works for the velocity
branch σ=−1 in its subluminal neighborhood. -/
theorem quartic_ratio (T h σ : ℝ) (hh : 0<h) :
    Tendsto (fun s ↦ (T/h*(1-Real.sqrt (1+σ*h*s^2))+T*σ*s^2/2)/s^4) (𝓝[≠] 0)
      (𝓝 (T*h*σ^2/8)) := by
  let g := fun s : ℝ ↦ T*h*σ^2/(2*(1+Real.sqrt (1+σ*h*s^2))^2)
  have n : ∀ᶠ s in 𝓝 (0:ℝ),0<1+σ*h*s^2 :=
    (show ContinuousAt (fun s : ℝ ↦ 1+σ*h*s^2) 0 by fun_prop)
      (Ioi_mem_nhds (show 0<1+σ*h*(0:ℝ)^2 by simp))
  have cg : ContinuousAt g 0 := by unfold g; fun_prop (disch := positivity)
  have g0 : g 0=T*h*σ^2/8 := by simp [g]; ring
  rw [←g0]
  apply cg.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,(show 𝓝[≠] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds) n] with s hs hp
  have nz : s≠0 := hs
  let w := Real.sqrt (1+σ*h*s^2)
  have hw : 0≤w := Real.sqrt_nonneg _
  have hq : w^2=1+σ*h*s^2 := Real.sq_sqrt hp.le
  have two : (1-w+σ*h*s^2/2)*(2*(1+w)^2)= (σ*h*s^2)^2 := by
    rw [show σ*h*s^2=w^2-1 by linarith [hq]]; ring
  change T*h*σ^2/(2*(1+w)^2)= _
  change _=(T/h*(1-w)+T*σ*s^2/2)/s^4
  have rat := (eq_div_iff (by positivity : 2*(1+w)^2≠0)).mpr two
  rw [show T/h*(1-w)+T*σ*s^2/2=T/h*(1-w+σ*h*s^2/2) by field_simp <;> ring,rat]
  field_simp [show 1+w≠0 by positivity,hh.ne',nz] <;> ring

def magneticDifference (gs α C M B : ℝ) := magLag (tension3 gs α)
  (1+C/(2*Real.pi*α*M)^4) (2*Real.pi*α*B)-magLag (tension3 gs α) 1 (2*Real.pi*α*B)
def velocityDifference (gs α C M b : ℝ) := velLag (tension3 gs α)
  (1+C/(2*Real.pi*α*M)^4) (2*Real.pi*α*b)-velLag (tension3 gs α) 1 (2*Real.pi*α*b)

private theorem physical_scaling {T h : ℝ} (hh : 0<h) (k σ : ℝ) (_hk : k≠0) :
    Tendsto (fun b ↦ ((T/h*(1-Real.sqrt (1+σ*h*(k*b)^2)))-
      T*(1-Real.sqrt (1+σ*(k*b)^2)))/b^4) (𝓝[≠] 0) (𝓝 (T*(h-1)*σ^2*k^4/8)) := by
  have A := quartic_ratio T h (σ*k^2) hh
  have B := quartic_ratio T 1 (σ*k^2) (by norm_num)
  have hlim := A.sub B
  convert hlim using 1
  · funext b
    simp only [Pi.sub_apply,div_one,one_mul,mul_one]
    rw [show σ*h*(k*b)^2=σ*k^2*h*b^2 by ring,show σ*(k*b)^2=σ*k^2*b^2 by ring]
    ring
  · ring

theorem D3_probe_quartic {gs α C M r : ℝ} (hg : 0<gs) (hα : 0<α) (hM : 0<M)
    (hr : 0<r) (N : ℕ) (flux : magneticFiveFlux gs 1 C r=(2*Real.pi)^4*α^2*N) :
    Tendsto (fun B ↦ magneticDifference gs α C M B/B^4) (𝓝[≠] 0)
        (𝓝 ((N:ℝ)/(16*Real.pi^2*M^4))) ∧
    Tendsto (fun b ↦ velocityDifference gs α C M b/b^4) (𝓝[≠] 0)
        (𝓝 ((N:ℝ)/(16*Real.pi^2*M^4))) := by
  have q := (quantized_flux_iff_charge hg hr 1 C N).mp flux
  let h := 1+C/(2*Real.pi*α*M)^4
  have hh : 0<h := by unfold h; rw [q]; positivity
  have k : 2*Real.pi*α≠0 := by positivity
  have m := physical_scaling (T:=tension3 gs α) hh (2*Real.pi*α) 1 k
  have v := physical_scaling (T:=tension3 gs α) hh (2*Real.pi*α) (-1) k
  have e : tension3 gs α*(h-1)*(2*Real.pi*α)^4/8=(N:ℝ)/(16*Real.pi^2*M^4) := by
    unfold tension3 h; rw [q]; field_simp; ring
  simp only [one_pow,neg_one_sq,mul_one,one_mul,neg_one_mul,e] at m v
  constructor
  · apply m.congr; intro B
    rw [magneticDifference,(lagrangians hh ..).1,(lagrangians (by norm_num : 0<(1:ℝ)) ..).1]; simp
  · apply v.congr; intro B
    rw [velocityDifference,(lagrangians hh ..).2,(lagrangians (by norm_num : 0<(1:ℝ)) ..).2]
    simp [sub_eq_add_neg]

#print axioms actual_DBIs
#print axioms D3_probe_quartic
end AdS5CFT4.Moduli.Probe4
