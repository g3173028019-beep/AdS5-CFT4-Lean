import AdS5CFT4.Perturbative.PPWaveWorldsheet
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Penrose blowup of the actual equal-radius global AdS₅×S⁵ metric

ρ=εr, θ=εy, t=x⁺+ε²x⁻/2, ψ=x⁺−ε²x⁻/2 and L=1/ε. We evaluate the complete
metric on two arbitrary velocities and take ε→0⁺. Cancellation of the two
diverging timelike/spacelike kinetic terms is exact at finite radius. Angular
directions are honest tangent vectors to the two unit S³s. The result is the
same 8-coordinate Brinkmann bilinear form used in the worldsheet code.
Metric only: the limiting RR five-form, fermions and global string quantization
are not supplied by this theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Penrose
open Filter Real
open scoped Topology BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

abbrev Four := Fin 4 → ℝ
def d4 (u v : Four) : ℝ := ∑ i, u i*v i
def rvec (r dr : ℝ) (n dn : Four) : Four := fun i => dr*n i+r*dn i

theorem d4_symm (u v : Four) : d4 u v = d4 v u := by simp [d4,mul_comm]

theorem d4_rvec (r a b : ℝ) (n v w : Four) (hn : d4 n n=1)
    (hv : d4 n v=0) (hw : d4 n w=0) :
    d4 (rvec r a n v) (rvec r b n w) = a*b+r^2*d4 v w := by
  have h : d4 v n=0 := (d4_symm v n).trans hv
  calc
    _ = a*b*d4 n n+a*r*d4 n w+r*b*d4 v n+r^2*d4 v w := by
      simp only [d4,rvec,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hn,hw,h]; ring

theorem dot_append (a b c d : Four) :
    PPWave.dot (Fin.append a b) (Fin.append c d) = d4 a c + d4 b d := by
  unfold PPWave.dot d4
  rw [Fin.sum_univ_add (fun i : Fin (4+4) => Fin.append a b i * Fin.append c d i)]
  simp only [Fin.append_left]
  congr 1

structure GlobalVel where
  dt : ℝ
  dψ : ℝ
  dρ : ℝ
  dθ : ℝ
  dn : Four
  dk : Four

structure Vel where
  p : ℝ
  q : ℝ
  dr : ℝ
  dy : ℝ
  dn : Four
  dk : Four

def global (L ρ θ : ℝ) (v w : GlobalVel) : ℝ :=
  L^2*(-Real.cosh ρ^2*v.dt*w.dt+v.dρ*w.dρ+Real.sinh ρ^2*d4 v.dn w.dn
    +Real.cos θ^2*v.dψ*w.dψ+v.dθ*w.dθ+Real.sin θ^2*d4 v.dk w.dk)

def push (e : ℝ) (v : Vel) : GlobalVel :=
  ⟨v.p+e^2*v.q/2,v.p-e^2*v.q/2,e*v.dr,e*v.dy,v.dn,v.dk⟩

/-- Literally differentiating the two null coordinate combinations recovers
the two components of the velocity used in the incoming global metric. -/
theorem null_push {x y : ℝ → ℝ} {t a b : ℝ} (e : ℝ) (hx : HasDerivAt x a t)
    (hy : HasDerivAt y b t) :
    HasDerivAt (fun s => x s+e^2*y s/2) (a+e^2*b/2) t ∧
    HasDerivAt (fun s => x s-e^2*y s/2) (a-e^2*b/2) t :=
  ⟨hx.add ((hy.const_mul (e^2)).div_const 2),hx.sub ((hy.const_mul (e^2)).div_const 2)⟩

def scaled (f : ℝ → ℝ) (e r : ℝ) : ℝ := r*dslope f 0 (e*r)

theorem scaled_exact (f : ℝ → ℝ) (hf : f 0=0) (e r : ℝ) :
    e*scaled f e r=f (e*r) := by
  rw [scaled,←mul_assoc]
  simpa [hf,smul_eq_mul] using sub_smul_dslope f 0 (e*r)

theorem scaled_cont (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0) (r : ℝ) :
    ContinuousAt (fun e => scaled f e r) 0 := by
  unfold scaled
  apply continuousAt_const.mul
  have h : ContinuousAt (dslope f 0) ((0:ℝ)*r) := by simpa using (continuousAt_dslope_same.mpr hf)
  have hg : ContinuousAt (fun e : ℝ => e*r) 0 := by fun_prop
  exact h.comp (f := fun e : ℝ => e*r) hg

def regular (e r y : ℝ) (v w : Vel) : ℝ :=
  -(v.p*w.q+v.q*w.p)
    -(scaled Real.sinh e r)^2*(v.p+e^2*v.q/2)*(w.p+e^2*w.q/2)
    -(scaled Real.sin e y)^2*(v.p-e^2*v.q/2)*(w.p-e^2*w.q/2)
    +v.dr*w.dr+v.dy*w.dy+(scaled Real.sinh e r)^2*d4 v.dn w.dn+(scaled Real.sin e y)^2*d4 v.dk w.dk

theorem finite_pullback (e r y : ℝ) (he : e≠0) (v w : Vel) :
    global e⁻¹ (e*r) (e*y) (push e v) (push e w) = regular e r y v w := by
  unfold global push regular
  rw [Real.cosh_sq,Real.cos_sq',←scaled_exact Real.sin Real.sin_zero e y,
    ←scaled_exact Real.sinh Real.sinh_zero e r]
  field_simp [he]
  ring

def transverse (r y : ℝ) (n k : Four) : PPWave.Trans :=
  Fin.append (fun i => r*n i) (fun i => y*k i)
def tangent (r y : ℝ) (n k : Four) (v : Vel) : PPWave.Tangent :=
  ⟨v.p,v.q,Fin.append (rvec r v.dr n v.dn) (rvec y v.dy k v.dk)⟩

theorem regular_zero (r y : ℝ) (n k : Four) (v w : Vel) (hn : d4 n n=1) (hk : d4 k k=1)
    (hvn : d4 n v.dn=0) (hwn : d4 n w.dn=0) (hvk : d4 k v.dk=0) (hwk : d4 k w.dk=0) :
    regular 0 r y v w =
      PPWave.metric (transverse r y n k) (tangent r y n k v) (tangent r y n k w) := by
  have T (a : ℝ) (u : Four) : d4 (fun i => a*u i) (fun i => a*u i)=a^2*d4 u u := by
    simp only [d4,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp [regular,scaled,PPWave.metric,transverse,tangent,dot_append,T,hn,hk,
    d4_rvec _ _ _ _ _ _ hn hvn hwn,d4_rvec _ _ _ _ _ _ hk hvk hwk]
  ring

theorem global_to_ppwave (r y : ℝ) (n k : Four) (v w : Vel) (hn : d4 n n=1) (hk : d4 k k=1)
    (hvn : d4 n v.dn=0) (hwn : d4 n w.dn=0) (hvk : d4 k v.dk=0) (hwk : d4 k w.dk=0) :
    Tendsto (fun e : ℝ => global e⁻¹ (e*r) (e*y) (push e v) (push e w)) (𝓝[>] 0)
      (𝓝 (PPWave.metric (transverse r y n k) (tangent r y n k v) (tangent r y n k w))) := by
  have a := scaled_cont Real.sinh (Real.hasDerivAt_sinh 0).differentiableAt r
  have b := scaled_cont Real.sin (Real.hasDerivAt_sin 0).differentiableAt y
  have c : ContinuousAt (fun e => regular e r y v w) 0 := by unfold regular; fun_prop
  rw [←regular_zero r y n k v w hn hk hvn hwn hvk hwk]
  apply c.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (finite_pullback e r y (show 0<e from he).ne' v w).symm

end AdS5CFT4.Perturbative.Penrose
#print axioms AdS5CFT4.Perturbative.Penrose.finite_pullback
#print axioms AdS5CFT4.Perturbative.Penrose.global_to_ppwave
