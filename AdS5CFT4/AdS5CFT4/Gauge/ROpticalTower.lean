import AdS5CFT4.Gauge.ROpticalBoundary
import AdS5CFT4.Gauge.ROpticalHorizon

/-! # Two exact towers of homogeneous R-current quasinormal modes
Every n=m+1, m≥0: the actual gauge field at ω/(2πT)=±n−in is regular
and nonzero on the EF future horizon, normalizable at the AdS boundary
and solves the original source-free Maxwell equation on the whole exterior.
No numerical frequency fit, and no assumption of QNM completeness. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics
open Complex Set Filter Polynomial AdS5CFT4.Moduli.Black
open scoped Topology Polynomial

def level (m:ℕ):ℂ:=(m:ℂ)+1
def branchB (side:Bool) (m:ℕ):=if side then -I*level m else I*level m
def rate (side:Bool) (m:ℕ):=2*(branchB side m-level m)
def overtone (side:Bool) (m:ℕ):=polynomial m (1+branchB side m)
theorem normalized_frequency (s:Bool) (m:ℕ):I*rate s m/2=(if s then level m else -level m)-I*level m:=by
  cases s <;> simp [rate,branchB] <;> ring_nf <;> simp [I_sq] <;> ring
private theorem quantized (s:Bool) (m:ℕ):(branchB s m)^2+(level m)^2=0:=by
  cases s <;> simp [branchB,mul_pow,I_sq]
private theorem nonres (s:Bool) (m j:ℕ):(j:ℂ)+(1-(m:ℂ)+(1+branchB s m)-2)≠0:=by
  intro h;have e:=congrArg Complex.im h
  cases s <;> simp [branchB,level] at e <;> linarith [Nat.cast_nonneg (α:=ℝ) m]
theorem no_horizon_zero (s:Bool) (m:ℕ):(mode (overtone s m) (rate s m) 1)≠0:=by
  unfold mode j0;apply mul_ne_zero (Complex.exp_ne_zero _) _
  rw [show zc ((1:ℝ):ℂ)=1 by norm_num [zc],one_mul]
  exact regular_horizon_value m (1+branchB s m) (nonres s m)

theorem compact_optical (s:Bool) (m:ℕ) {x:ℝ} (hx:0≤x):
    ode (rate s m) x (mode (overtone s m) (rate s m) x) (first (overtone s m) (rate s m) x)
      (second (overtone s m) (rate s m) x)=0:=by
  let P:=overtone s m;let b:=branchB s m;let n:=level m;let l:=rate s m
  let f:=P.eval (zc x);let d:=P.derivative.eval (zc x);let dd:=P.derivative.derivative.eval (zc x)
  have form:zc x*(1-zc x)*dd+(2-(3-n+b)*zc x)*d+(n-1)*(1+b)*f=0:=by
    have e:=gauss_equation m (1+b) (zc x)
    change zc x*(1-zc x)*dd+(2-(1-(m:ℂ)+(1+b))*zc x)*d+(m:ℂ)*(1+b)*f=0 at e
    change zc x*(1-zc x)*dd+(2-(3-((m:ℂ)+1)+b)*zc x)*d+(((m:ℂ)+1)-1)*(1+b)*f=0;linear_combination e
  have n1:1+(x:ℂ)≠0:=by exact_mod_cast (show 1+x≠0 by linarith)
  have n2:1+(x:ℂ)^2≠0:=by exact_mod_cast (show 1+x^2≠0 by positivity)
  have E:=transform n1 n2 b n f d dd
  change ode l x (j0 x f) (j1 l x f d) (j2 l x f d dd)=_ at E
  have Q:b^2+n^2=0:=quantized s m
  rw [form,Q,mul_zero,mul_zero,zero_mul,sub_zero] at E
  change ode l x (efactor l x*j0 x f) (efactor l x*j1 l x f d) (efactor l x*j2 l x f d dd)=0
  unfold ode at E ⊢;linear_combination efactor l x*E

theorem homogeneous_towers {L H g2:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) (side:Bool) (m:ℕ):
    let A:=mode (overtone side m) (rate side m)
    A 1≠0 ∧ DifferentiableAt ℝ A 1 ∧
    Tendsto (spatialA H A) atTop (𝓝 0) ∧ Tendsto (opticalJ L H g2 (rate side m) A) atTop (𝓝 (4*scaleJ L H g2)) ∧
    ∀r:ℝ,H≤r→HasDerivAt (opticalJ L H g2 (rate side m) A)
       (RDiff.sDim L H (rate side m)*canonical L H g2 (rate side m) A r .v (.x 0)) r:=by
  let P:=overtone side m;let l:=rate side m
  have uv:=boundary_current hL hH hg (P:=P) (boundary_polynomial m _) l
  refine ⟨no_horizon_zero side m,(mode_jet P l (by norm_num:0≤(1:ℝ))).1.differentiableAt,uv.1,uv.2,?_⟩
  intro r hr;have pr:=hH.trans_le hr;have x:=div_pos hH pr
  exact original_equation hL hH hg pr (A:=mode P l) (B:=first P l) (D:=second P l)
    (fun _ h=>(mode_jet P l h.le).1) (mode_jet P l x.le).2 (compact_optical side m x.le)
#print axioms normalized_frequency
#print axioms homogeneous_towers
end AdS5CFT4.Gauge.ROptics
