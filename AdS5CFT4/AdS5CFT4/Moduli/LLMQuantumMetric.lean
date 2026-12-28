import AdS5CFT4.Moduli.LLMQuantumBulk
import AdS5CFT4.Moduli.LLMConnectionBounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The finite-rank Husimi sea, inserted as smooth gray boundary data
in the classical LLM integral transform, has the correct regular bulk
metric limit, for every pair of velocities at fixed positive height.
This is not an assertion that a finite-N gray boundary is a nonsingular
classical ten-dimensional background. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Metric MeasureTheory Filter AdS5CFT4.Perturbative.Penrose
open scoped Topology ComplexConjugate
def radialV(N:ℕ)(r y:ℝ):ℝ:=∫p:ℂ,(r*VY (r-p.re) (-p.im) y)*soft N p
theorem quantumV {r y:ℝ}(hr:0≤r)(hy:0<y):
    Tendsto (fun N↦radialV N r y) atTop (𝓝 (diskV 1 r y)):=by
  have ip:=((connection_kernels hy).2.comp_sub_left (r:ℂ)).const_mul r
  have fi:Integrable (fun p:ℂ↦r*VY (r-p.re) (-p.im) y):=by
    simpa only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,zero_sub] using ip
  rw [←(disk_convolution (by norm_num:0≤(1:ℝ)) hr hy).2]
  exact all_probes _ fi
/-- The second, radial component of the angular connection is exactly
zero before even taking the rank limit, by true planar reflection. -/
theorem radial_reflection (g:ℂ→ℝ)(sym:∀p,g (conj p)=g p)(r y:ℝ):
    (∫p:ℂ,VX (r-p.re) (-p.im) y*g p)=0:=by
  let f:=fun p:ℂ↦VX (r-p.re) (-p.im) y*g p
  have eq(p:ℂ):f (conj p)= -f p:=by
    simp only [f,sym,Complex.conj_re,Complex.conj_im,neg_neg,VX,den,neg_sq];ring
  have obs:(∫p:ℂ,f (conj p))=∫p:ℂ,f p:=Complex.conjLIE.measurePreserving.integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding f
  simp_rw [eq] at obs;rw [integral_neg] at obs;change (∫p:ℂ,f p)=0;linarith
theorem finite_radial_component(N:ℕ)(r y:ℝ):(∫p:ℂ,VX (r-p.re) (-p.im) y*soft N p)=0:=
  radial_reflection _ (by intro p;simp [soft]) r y
def normMetric(y r z V:ℝ)(v w:GlobalVel)(vr vy wr wy:ℝ):ℝ:=
  -hInv y z*(v.dt+V*(v.dψ+v.dt))*(w.dt+V*(w.dψ+w.dt))+
    (vr*wr+vy*wy+r^2*(v.dψ+v.dt)*(w.dψ+w.dt))/hInv y z+
    spherePlus y z*d4 v.dn w.dn+sphereMinus y z*d4 v.dk w.dk
theorem soft_metric {r y:ℝ}(hr:0≤r)(hy:0<y)(v w:GlobalVel)(vr vy wr wy:ℝ):
    Tendsto (fun N↦normMetric y r (softBulk N (r:ℂ) y) (radialV N r y) v w vr vy wr wy)
      atTop (𝓝 (LLMmetric 1 r y v w vr vy wr wy)):=by
  let z:=diskZ 1 r y
  let V:=diskV 1 r y
  have zs:=disk_range (by norm_num:0<(1:ℝ)) hy r
  have lo:0<1-2*z:=by dsimp [z];linarith [zs.2]
  have hi:0<1+2*z:=by dsimp [z];linarith [zs.1]
  have sq:0<1-4*z^2:=by nlinarith [mul_pos lo hi]
  have hn:hInv y z≠0:=by unfold hInv;positivity
  have hc:ContinuousAt (hInv y) z:=by unfold hInv;fun_prop (disch:=positivity)
  have pc:ContinuousAt (spherePlus y) z:=by unfold spherePlus;fun_prop (disch:=exact lo.ne')
  have mc:ContinuousAt (sphereMinus y) z:=by unfold sphereMinus;fun_prop (disch:=exact hi.ne')
  let X:=fun N↦softBulk N (r:ℂ) y
  let Y:=fun N↦radialV N r y
  have x:Tendsto X atTop (𝓝 z):=finite_to_disk hr hy
  have yy:Tendsto Y atTop (𝓝 V):=quantumV hr hy
  have h:=(hc.tendsto.comp x)
  have p:=(pc.tendsto.comp x)
  have m:=(mc.tendsto.comp x)
  change Tendsto (fun N↦normMetric y r (X N) (Y N) v w vr vy wr wy) atTop (𝓝 (normMetric y r z V v w vr vy wr wy))
  unfold normMetric
  exact (((h.neg.mul ((yy.mul_const _).const_add _)).mul ((yy.mul_const _).const_add _)).add
    (tendsto_const_nhds.div h hn)).add (p.mul_const _) |>.add (m.mul_const _)
#print axioms soft_metric
#print axioms finite_radial_component
end AdS5CFT4.Moduli.LLM
