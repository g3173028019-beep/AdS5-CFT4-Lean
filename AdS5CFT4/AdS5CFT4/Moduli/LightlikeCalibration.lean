import AdS5CFT4.Moduli.LightlikeOptical
import AdS5CFT4.Moduli.LightlikeBeta
/-! Calibration of the genuinely horizon-joining long lightlike saddle.
Signed transverse and optical radial velocities may reverse; only their
net displacements on the two legs enter the lower bound. The long saddle
is explicitly realized by a straight line in each optical copy. -/
noncomputable section
namespace AdS5CFT4.Moduli.Lightlike
open Real Set MeasureTheory
def span(f:ℝ→ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,f t
def arc(p w:ℝ→ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,sqrt ((p t)^2+(w t)^2)
def hasLength(p w:ℝ→ℝ):Prop:=IntegrableOn p (Ioo 0 1) ∧ IntegrableOn w (Ioo 0 1) ∧
  IntegrableOn (fun t=>sqrt ((p t)^2+(w t)^2)) (Ioo 0 1)
def dist2(ℓ A:ℝ):ℝ:=sqrt (ℓ^2+(2*A)^2)
def height(L H:ℝ):ℝ:=L^2/H*opticalI
theorem wspan (L H:ℝ):span (opticalWeight L H)=height L H:=by
  change (∫t in Ioo (0:ℝ) 1,(L^2/H)*(1/sqrt (1-t^4)))=_;rw [integral_const_mul];rfl
theorem wint(L H:ℝ):IntegrableOn (opticalWeight L H) (Ioo 0 1):=opt_integrable.const_mul _
theorem project_le {a b:ℝ}(unit:a^2+b^2=1)(p w:ℝ):a*p+b*w≤sqrt (p^2+w^2):=by
  by_cases pos:0≤a*p+b*w
  · apply (sq_le_sq₀ pos (sqrt_nonneg _)).mp;rw [sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (a*w-b*p),congrArg (·*(p^2+w^2)) unit]
  · exact (le_of_not_ge pos).trans (sqrt_nonneg _)
theorem project_arc {a b:ℝ}(unit:a^2+b^2=1){p w:ℝ→ℝ}(rect:hasLength p w):
    a*span p+b*span w≤arc p w:=by
  have m:=integral_mono_ae ((rect.1.const_mul a).add (rect.2.1.const_mul b)) rect.2.2
    (Filter.Eventually.of_forall fun t=>project_le unit (p t) (w t))
  change (∫t in Ioo (0:ℝ) 1,(a*p t+b*w t))≤_ at m
  rwa [integral_add (rect.1.const_mul a) (rect.2.1.const_mul b),integral_const_mul,integral_const_mul] at m
theorem horizon_bound {p q w z:ℝ→ℝ}{ℓ A:ℝ}(aPos:0<A)(hp:hasLength p w)(hq:hasLength q z)
    (width:span p+span q=ℓ)(rad:span w+span z=2*A):
    dist2 ℓ A≤arc p w+arc q z:=by
  let D:=dist2 ℓ A;have d:0<D:=by dsimp [D,dist2];positivity
  have sq:D^2=ℓ^2+(2*A)^2:=sq_sqrt (by positivity)
  have e:(ℓ/D)^2+(2*A/D)^2=1:=by field_simp [d.ne'];linear_combination -sq
  have p1:=project_arc e hp;have p2:=project_arc e hq
  calc dist2 ℓ A=(ℓ/D)*(span p+span q)+(2*A/D)*(span w+span z):=by rw [width,rad];change D=_;field_simp [d.ne'];linear_combination sq
       _≤_:=by linarith

def minimizingSlope(L H ℓ t:ℝ):ℝ:=ℓ/(2*height L H)*opticalWeight L H t
theorem minimizing_physical {L H:ℝ}(hL:0<L)(hH:0<H)(ℓ:ℝ):
    hasLength (minimizingSlope L H ℓ) (opticalWeight L H) ∧
    2*span (minimizingSlope L H ℓ)=ℓ ∧ 2*arc (minimizingSlope L H ℓ) (opticalWeight L H)=dist2 ℓ (height L H):=by
  let A:=height L H;let k:=ℓ/(2*A)
  have ap:0<A:=by dsimp [A,height];positivity [optical_pos]
  have w:=wint L H
  have ae(t:ℝ):sqrt ((minimizingSlope L H ℓ t)^2+(opticalWeight L H t)^2)=sqrt (1+k^2)*opticalWeight L H t:=by
    have zz:0≤opticalWeight L H t:=by unfold opticalWeight inverseRoot;positivity
    change sqrt ((k*_)^2+_^2)=_
    rw [show (k*opticalWeight L H t)^2+(opticalWeight L H t)^2=(1+k^2)*(opticalWeight L H t)^2 by ring,
      sqrt_mul (by positivity),sqrt_sq zz]
  have ra:arc (minimizingSlope L H ℓ) (opticalWeight L H)=sqrt (1+k^2)*A:=by
    unfold arc;simp only [ae,integral_const_mul];exact congrArg (sqrt (1+k^2)*·) (wspan L H)
  refine ⟨⟨w.const_mul _,w,(w.const_mul (sqrt (1+k^2))).congr (Filter.Eventually.of_forall fun t=> (ae t).symm)⟩,?_,?_⟩
  · change 2*(∫t in Ioo (0:ℝ) 1,k*opticalWeight L H t)=ℓ
    rw [integral_const_mul];change 2*(k*span (opticalWeight L H))=ℓ;rw [wspan];change 2*(ℓ/(2*A)*A)=ℓ;field_simp [ap.ne']
  · rw [ra];change 2*(sqrt (1+k^2)*A)=sqrt (ℓ^2+(2*A)^2)
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)];dsimp [k];field_simp [ap.ne'] <;> ring
theorem length_minimizer {L H:ℝ}(hL:0<L)(hH:0<H){p q:ℝ→ℝ}
    (hp:hasLength p (opticalWeight L H))(hq:hasLength q (opticalWeight L H))(ℓ:ℝ)(w:span p+span q=ℓ):
    2*arc (minimizingSlope L H ℓ) (opticalWeight L H)≤arc p (opticalWeight L H)+arc q (opticalWeight L H):=by
  rw [(minimizing_physical hL hH ℓ).2.2]
  apply horizon_bound (by unfold height;positivity [optical_pos]) hp hq w
  rw [wspan];ring
#print axioms horizon_bound
#print axioms length_minimizer
end AdS5CFT4.Moduli.Lightlike
