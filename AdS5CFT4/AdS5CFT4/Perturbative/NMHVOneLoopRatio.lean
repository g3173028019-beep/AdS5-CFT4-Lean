import AdS5CFT4.Perturbative.NMHVDilogReflection
/-! # One-loop finite six-point ratio and its boundary conditions.
The known parity-even scalar coefficient in the planar one-loop
ratio (Dixon–Drummond–Henn 1111.1704 eq. 2.31) is physical input.
Here every Li₂ is the actual proved real parameter period, including
the Euler reflection derived by FTC. The spurious difference and
collinear sum simplify identically before taking any singular limit.
Consequently the joint collinear limit is path-independent in the
positive unit-cross-ratio domain, not a one-dimensional substitution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NMHV.Dilog
open Real Set Filter
open scoped Topology
def V1 (u v w:ℝ):ℝ:=
  (-log u*log w+log (u*w)*log v+D (1-u)+D (1-v)+D (1-w)-2*(π^2/6))/2
theorem V1_reflection (u v w:ℝ):V1 w v u=V1 u v w:=by
  unfold V1
  rw [mul_comm w u]
  ring
theorem V1_spurious_difference {u v w:ℝ} (U:0<u) (V:0<v) (W:0<w):
    V1 u v w-V1 w u v=log w*(log v-log u):=by
  unfold V1
  rw [log_mul U.ne' W.ne',log_mul W.ne' V.ne']
  ring
theorem V1_spurious_value {u v:ℝ} (U:0<u) (V:0<v):V1 u v 1=V1 1 u v:=by
  rw [←sub_eq_zero,V1_spurious_difference U V zero_lt_one,log_one,zero_mul]
theorem V1_collinear_sum {u v w:ℝ} (U:0<u) (V:0<v) (W:0<w):
    V1 u v w+V1 w u v=
      log u*log v+D (1-u)+D (1-v)+D (1-w)-2*(π^2/6):=by
  unfold V1
  rw [log_mul U.ne' W.ne',log_mul W.ne' V.ne']
  ring
theorem D_tendsto {α:Type*} {l:Filter α} {f:α→ℝ} {x:ℝ}
    (X:x∈Icc 0 1) (H:Tendsto f l (𝓝 x)) (E:∀ᶠy in l,f y∈Icc 0 1):
    Tendsto (fun y=>D (f y)) l (𝓝 (D x)):=
  (D_cont x X).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨H,E⟩)
theorem V1_joint_spurious {α:Type*} {l:Filter α} {u v w:α→ℝ} {u₀ v₀:ℝ}
    (U₀:0<u₀) (V₀:0<v₀) (U:Tendsto u l (𝓝 u₀)) (V:Tendsto v l (𝓝 v₀))
    (W:Tendsto w l (𝓝 1)) (E:∀ᶠx in l,0<u x∧0<v x∧0<w x):
    Tendsto (fun x=>V1 (u x) (v x) (w x)-V1 (w x) (u x) (v x)) l (𝓝 0):=by
  have A: Tendsto (fun x=>log (w x)) l (𝓝 0):=by
    have L:Tendsto (log ∘ w) l (𝓝 (log (1:ℝ))):=(continuousAt_log one_ne_zero).tendsto.comp W
    rw [log_one] at L
    exact L
  have B:=((continuousAt_log V₀.ne').tendsto.comp V).sub
    ((continuousAt_log U₀.ne').tendsto.comp U)
  have H:=A.mul B
  rw [zero_mul] at H
  apply H.congr'
  filter_upwards [E] with x X
  exact (V1_spurious_difference X.1 X.2.1 X.2.2).symm
theorem V1_joint_collinear {α:Type*} {l:Filter α} {u v w:α→ℝ} {x₀:ℝ}
    (A:0<x₀) (B:x₀<1) (U:Tendsto u l (𝓝 x₀)) (V:Tendsto v l (𝓝 (1-x₀)))
    (W:Tendsto w l (𝓝 0)) (E:∀ᶠx in l,
      (u x∈Ioc 0 1)∧(v x∈Ioc 0 1)∧(w x∈Ioc 0 1)):
    Tendsto (fun x=>V1 (u x) (v x) (w x)+V1 (w x) (u x) (v x)) l (𝓝 0):=by
  have U':Tendsto (fun x=>D (1-u x)) l (𝓝 (D (1-x₀))):=
    D_tendsto ⟨by linarith,by linarith⟩ (tendsto_const_nhds.sub U) (E.mono fun _ X=>⟨by linarith [X.1.2],by linarith [X.1.1]⟩)
  have V':Tendsto (fun x=>D (1-v x)) l (𝓝 (D x₀)):=by
    have H:=D_tendsto (x:=1-(1-x₀)) (show 1-(1-x₀)∈Icc (0:ℝ) 1 by constructor <;>linarith)
      (tendsto_const_nhds.sub V) (E.mono fun _ X=>⟨by linarith [X.2.1.2],by linarith [X.2.1.1]⟩)
    simpa only [sub_sub_cancel] using H
  have W':Tendsto (fun x=>D (1-w x)) l (𝓝 (π^2/6)):=by
    have H:=D_tendsto (x:=1-0) (show 1-0∈Icc (0:ℝ) 1 by norm_num)
      (tendsto_const_nhds.sub W) (E.mono fun _ X=>⟨by linarith [X.2.2.2],by linarith [X.2.2.1]⟩)
    simpa only [sub_zero,D_one] using H
  have L:=((continuousAt_log A.ne').tendsto.comp U).mul
    ((continuousAt_log (sub_ne_zero.mpr B.ne')).tendsto.comp V)
  have C:Tendsto (fun _ :α=>2*(π^2/6)) l (𝓝 (2*(π^2/6))):=tendsto_const_nhds
  have H:=(((L.add U').add V').add W').sub C
  have J:log x₀*log (1-x₀)+D (1-x₀)+D x₀+π^2/6-2*(π^2/6)=0:=by
    calc
      _=(D x₀+D (1-x₀)+log x₀*log (1-x₀))-π^2/6:=by ring
      _=0:=by rw [actual_Euler_reflection A B,sub_self]
  rw [J] at H
  apply H.congr'
  filter_upwards [E] with x X
  exact (V1_collinear_sum X.1.1 X.2.1.1 X.2.2.1).symm
end AdS5CFT4.Perturbative.NMHV.Dilog
#print axioms AdS5CFT4.Perturbative.NMHV.Dilog.V1_joint_spurious
#print axioms AdS5CFT4.Perturbative.NMHV.Dilog.V1_joint_collinear
