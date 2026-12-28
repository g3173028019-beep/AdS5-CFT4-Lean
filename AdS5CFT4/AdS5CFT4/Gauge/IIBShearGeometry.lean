import AdS5CFT4.Gauge.IIBShearDirections
/-! # Trace-free metric shear of the actual black membrane
Use the principal axes of the xy shear. Their metric factors are
exp(+εφ), exp(−εφ). Their product is identically one. Compute not only
the linear Riemann tensor but also the quadratic curvature term, which
contributes to the generalized momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization BlackStringCartan BlackStringWeyl AdS5CFT4.Moduli.Black Real
def σ (i:Fin 4):ℝ:=signAxis (code5 (some i))
def frameShear (L H ε:ℝ) (φ:ℝ→ℝ) (r:ℝ) (i:Fin 4):=exteriorScale L H r i*exp (-ε*σ i*φ r/2)
def qShift (L H r ε v:ℝ) (i:Fin 4):=spacetimeQ L H r i+ε*σ i*(red L H r*v/2)
def dShift (L H r ε v d:ℝ) (i:Fin 4):=radialQ L H r i+ε*σ i*(lapseD L H r*v/4+lapse L H r*d/2)
theorem volume_fixed (ε φ:ℝ):(∏i:Fin 4,exp (ε*σ i*φ))=1:=by
  norm_num [Fin.prod_univ_succ,σ,code5,signAxis,←Real.exp_add]
theorem frame_derivative {L H r ε v:ℝ} {φ:ℝ→ℝ} (hL:0<L) (hH:0≤H) (hr:H<r)
    (hv:HasDerivAt φ v r) (i:Fin 4):
    red L H r*deriv (fun s=>frameShear L H ε φ s i) r = -qShift L H r ε v i*frameShear L H ε φ r i:=by
  have p:0<red L H r:=sqrt_pos.2 (lapse_pos hL hH hr)
  have rr:=lt_of_le_of_lt hH hr
  have A:DifferentiableAt ℝ (fun s=>exteriorScale L H s i) r:=by
    unfold exteriorScale;split_ifs
    · exact (differentiableAt_const _).div (derivative_red hL hH hr).differentiableAt p.ne'
    · exact (differentiableAt_const _).div differentiableAt_id rr.ne'
  have B:=((hv.const_mul (-ε*σ i)).div_const 2).exp
  have D:=(A.hasDerivAt.mul B).deriv
  change red L H r*deriv (fun s=>exteriorScale L H s i*exp ((-ε*σ i)*φ s/2)) r=_
  simp only [Pi.mul_def,Function.comp_def] at D
  rw [D];dsimp [qShift,frameShear]
  have F:=bracket_from_metric hL hH hr i
  linear_combination exp (-ε*σ i*φ r/2)*F
theorem proper_jet {L H r ε v d:ℝ} {V:ℝ→ℝ} (hL:0<L) (hH:0≤H) (hr:H<r)
    (hv:HasDerivAt V d r) (zero:V r=v) (i:Fin 4):
    red L H r*deriv (fun s=>qShift L H s ε (V s) i) r = dShift L H r ε v d i:=by
  have p:0<red L H r:=sqrt_pos.2 (lapse_pos hL hH hr)
  have rr:=lt_of_le_of_lt hH hr
  have R:=derivative_red hL hH hr
  have A:DifferentiableAt ℝ (fun s=>spacetimeQ L H s i) r:=by
    unfold spacetimeQ;split_ifs
    · exact (lapse_second L H rr).differentiableAt.div ((R.const_mul 2).differentiableAt) (by positivity)
    · exact R.differentiableAt.div differentiableAt_id rr.ne'
  have D:=(A.hasDerivAt.add (((R.mul hv).div_const 2).const_mul (ε*σ i))).deriv
  simp only [Pi.add_def,Pi.mul_def] at D
  unfold qShift dShift radialQ;rw [D];simp only [zero]
  have S:(red L H r)^2=lapse L H r:=sq_sqrt (lapse_pos hL hH hr).le
  rw [←S];field_simp [p.ne'] <;> ring
def P (f f' r v d:ℝ):= -(f*d/2+(f'/4+f/r)*v)
def Q (f' v:ℝ):= -(f'*v/4)
def T (f r v:ℝ):= -(f*v/(2*r))
def U (f v:ℝ):= -(f*v^2/4)
def shearJet (key:ι→ℕ) [Fintype ι] [DecidableEq ι] (p q t u ε:ℝ) :Weight ι ℝ:=fun i j=>
  ε*(p*(raw key .P i j:ℝ)+q*(raw key .Q i j:ℝ)+t*(raw key .T i j:ℝ))+ε^2*u*(raw key .U i j:ℝ)
theorem sectional_jet {L H r:ℝ} (hL:0<L) (hH:0≤H) (hr:H<r) (ε v d:ℝ) (i j:I):
    sectionK (qShift L H r ε v) (dShift L H r ε v d) i j =
      sectionK (spacetimeQ L H r) (radialQ L H r) i j +
      shearJet code5 (P (lapse L H r) (lapseD L H r) r v d) (Q (lapseD L H r) v)
        (T (lapse L H r) r v) (U (lapse L H r) v) ε i j:=by
  have p:0<red L H r:=sqrt_pos.2 (lapse_pos hL hH hr)
  have rr:=lt_of_le_of_lt hH hr
  have S:(red L H r)^2=lapse L H r:=sq_sqrt (lapse_pos hL hH hr).le
  rcases i with _|i <;>rcases j with _|j
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [sectionK,qShift,dShift,spacetimeQ,shearJet,raw,rawC,σ,code5,signAxis,spatial,P,Q,T,U]
  all_goals try rw [←S]
  all_goals field_simp [p.ne',rr.ne'] <;>ring
#print axioms frame_derivative
#print axioms proper_jet
#print axioms sectional_jet
end AdS5CFT4.Gauge.IIBShear
