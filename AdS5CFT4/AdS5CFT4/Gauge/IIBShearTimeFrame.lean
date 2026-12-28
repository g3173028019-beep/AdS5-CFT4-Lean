import AdS5CFT4.Gauge.IIBShearGeometry
/-! # The stationary clock source in the orthonormal frame
The radial and time derivatives of a volume-preserving shear enter the
Levi-Civita connection on different triples. Under τ↦−τ the second
component changes sign. This will exclude mixed clock/radial terms
without ever treating the full curvature as diagonal. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open Real Finset AdS5CFT4.Localization BlackStringCartan BlackStringWeyl
def normalSwap:I≃I:=Equiv.swap none (some 0)
def timeParity (i:I):ℝ:=if i=some 0 then -1 else 1
theorem time_sq (i:I):timeParity i^2=1:=by unfold timeParity;split_ifs <;>norm_num
def clockSlope (L H r E:ℝ) (i:Fin 4):=E*σ i/(2*red L H r)
def dClock (L H r E:ℝ) (i:Fin 4):= -E*σ i*AdS5CFT4.Moduli.Black.lapseD L H r/(4*AdS5CFT4.Moduli.Black.lapse L H r)
theorem actual_time (L H r E φ t:ℝ) (i:Fin 4):
  (red L H r)⁻¹*deriv (fun τ:ℝ=>exteriorScale L H r i*exp (-σ i*(E*τ+φ)/2)) t =
    -clockSlope L H r E i*(exteriorScale L H r i*exp (-σ i*(E*t+φ)/2)):=by
  have J:=((((((hasDerivAt_id' t).const_mul E).add_const φ).const_mul (-σ i)).div_const 2).exp.const_mul (exteriorScale L H r i)).deriv
  rw [J];simp [clockSlope];ring
theorem actual_dClock {L H r:ℝ} (hL:0<L) (hH:0≤H) (hr:H<r) (E:ℝ) (i:Fin 4):
  red L H r*deriv (fun s=>clockSlope L H s E i) r=dClock L H r E i:=by
  have p:0<red L H r:=sqrt_pos.2 (lapse_pos hL hH hr)
  have D:=((hasDerivAt_const r (E*σ i)).div ((derivative_red hL hH hr).const_mul 2) (by positivity)).deriv
  simp only [Pi.div_def] at D
  unfold clockSlope dClock;rw [D,←sq_sqrt (lapse_pos hL hH hr).le]
  change _ = -E*σ i*AdS5CFT4.Moduli.Black.lapseD L H r/(4*(red L H r)^2)
  field_simp [p.ne'] <;>ring
def Ω (q p:Fin 4→ℝ) (a b c:I):=omega q a b c+omega p (normalSwap a) (normalSwap b) (normalSwap c)
def bracket2 (q p:Fin 4→ℝ) (a b c:I):=BlackStringCartan.bracket q a b c+BlackStringCartan.bracket p (normalSwap a) (normalSwap b) (normalSwap c)
theorem LC (q p:Fin 4→ℝ) (a b c:I):Ω q p a b c+Ω q p a c b=0 ∧ Ω q p a b c-Ω q p b a c=bracket2 q p a b c:=by
  unfold Ω bracket2;constructor
  · linear_combination metric_connection q a b c+metric_connection p (normalSwap a) (normalSwap b) (normalSwap c)
  · linear_combination torsion q a b c+torsion p (normalSwap a) (normalSwap b) (normalSwap c)
theorem omega_sign (s:I→ℝ) (h:∀i,s i^2=1) (q:Fin 4→ℝ) (a b c:I):s a*s b*s c*omega q a b c=s none*omega q a b c:=by
  cases a <;>cases b <;>cases c <;>simp [omega] <;>split_ifs <;>subst_vars
  all_goals ring_nf <;>simp [h]
theorem omega_neg (p:Fin 4→ℝ) (a b c:I):omega (-p) a b c= -omega p a b c:=by
  cases a <;>cases b <;>cases c <;>simp [omega] <;>split_ifs <;>simp_all
theorem connection_reverse (q p:Fin 4→ℝ) (a b c:I):Ω q (-p) a b c=timeParity a*timeParity b*timeParity c*Ω q p a b c:=by
  have A:=omega_sign timeParity time_sq q a b c
  have B:=omega_sign (fun i=>timeParity (normalSwap i)) (fun i=>time_sq _) p (normalSwap a) (normalSwap b) (normalSwap c)
  have S (i:I):normalSwap (normalSwap i)=i:=Equiv.swap_apply_self _ _ _
  simp only [S] at B
  have t0:timeParity none=1:=by simp [timeParity]
  have t1:timeParity (normalSwap none)= -1:=by simp [timeParity,normalSwap]
  unfold Ω;rw [omega_neg,mul_add,A,B,t0,t1];ring
theorem bracket_reverse (q p:Fin 4→ℝ) (a b c:I):bracket2 q (-p) a b c=timeParity a*timeParity b*timeParity c*bracket2 q p a b c:=by
  rw [←(LC q (-p) a b c).2,←(LC q p a b c).2,connection_reverse,connection_reverse];ring
def curv2 (q p dq dp:Fin 4→ℝ) (a b c d:I):=
  (if a=none then Ω dq dp b d c else 0)-(if b=none then Ω dq dp a d c else 0)+
  ∑m,(Ω q p b d m*Ω q p a m c - Ω q p a d m*Ω q p b m c - bracket2 q p a b m*Ω q p m d c)
theorem riem_reverse (q p dq dp:Fin 4→ℝ) (a b c d:I):
    curv2 q (-p) dq (-dp) a b c d=timeParity a*timeParity b*timeParity c*timeParity d*curv2 q p dq dp a b c d:=by
  unfold curv2;simp_rw [connection_reverse,bracket_reverse]
  rw [mul_add,mul_sub,Finset.mul_sum]
  congr 1
  · have no:timeParity none=1:=rfl
    by_cases A:a=none <;>by_cases B:b=none <;>simp [A,B,no] <;>ring <;>simp
  · apply sum_congr rfl;intro i _
    ring_nf;simp only [time_sq,one_mul,mul_one]
#print axioms riem_reverse
end AdS5CFT4.Gauge.IIBShear
