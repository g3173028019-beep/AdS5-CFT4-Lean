import AdS5CFT4.Gauge.MagneticNullExterior

/-! Independent three electric polarizations on the equal-Cartan
magnetic STU background, with all scalars X_i=1. For each i the
true null field F_i has invariant F_i²=2(Bc/W)² independently of E_i.
Consequently the tracefree scalar-source rows coincide, while the
only additional stress in the metric is sum_i E_i²/2 in uu. The
original STU equations d*F_i+F_j∧F_k=0 are the physics input. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Real Matrix

abbrev Three:=Fin 3→ℝ

def normE (E:Three):ℝ:=∑i:Fin 3,E i^2

theorem norm_nonneg (E:Three):0≤normE E:=Finset.sum_nonneg fun i _=>sq_nonneg _

theorem same_scalar_source (P W h Bc:ℝ) (E:Three) (i j:Fin 3):
    normF P W h (E i) Bc=normF P W h (E j) Bc:=by rw [true_null_norm,true_null_norm]

def source3 (P W h Bc:ℝ) (E:Three) (i j:I):ℝ:=
  ∑c:Fin 3,traceReversed P W h (E c) Bc i j

theorem exact_total_stress (P W h Bc:ℝ) (E:Three) (i j:I) :
    source3 P W h Bc E i j=
      traceReversed P W h (sqrt (normE E)) (sqrt 3*Bc) i j:=by
  unfold source3
  simp_rw [true_stress_split]
  have hE:sqrt (normE E)^2=normE E:=sq_sqrt (norm_nonneg E)
  have hB:(sqrt 3*Bc)^2=3*Bc^2:=by rw [mul_pow,sq_sqrt (by norm_num)]
  have hB2:(sqrt 3*Bc/W)^2=3*(Bc/W)^2:=by rw [div_pow,hB,div_pow];ring
  have hE0:sqrt (E 0^2+E 1^2+E 2^2)^2=E 0^2+E 1^2+E 2^2:=by simpa [normE,Fin.sum_univ_three,add_assoc] using hE
  rw [hB2]
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [expectedStress,r,u,v,x,y,Fin.sum_univ_three,normE,hE,hE0,hB,add_assoc] <;>ring
  rw [hE0]
  ring

def Einstein3 (Q:Fields) (L Bc:ℝ) (E:Three) (t:ℝ):Prop:=
  ∀ i j:I,Ricci Q t i j= -4/L^2*gfield Q t i j+
    source3 (Q.p t) (Q.w t) (Q.h t) Bc E i j

theorem original_three_Einstein (Q:Fields) (L Bc:ℝ) (E:Three) (t:ℝ):
    Einstein3 Q L Bc E t ↔
      BaseEq L (sqrt 3*Bc) (Q.w t) (Q.A t) (Q.V t) (Q.a t) (Q.b t) ∧
      Q.p t*nullD (Q.A t) (Q.V t) (Q.d t) (Q.dd t)+normE E=0:=by
  unfold Einstein3
  simp_rw [exact_total_stress]
  change Einstein Q L (sqrt 3*Bc) (sqrt (normE E)) t ↔ _
  rw [original_Einstein]
  unfold NullEq
  rw [sq_sqrt (norm_nonneg E)]

/-- Actual cross-wedge F_j∧F_k on (ρ,u,x,y); linear in the two
electric amplitudes, even though the gravitational response is not. -/
def crossWedge (E G Bc:ℝ):ℝ:=
  F E Bc r u*F G Bc x y-F E Bc r x*F G Bc u y+F E Bc r y*F G Bc u x+
  F E Bc x y*F G Bc r u-F E Bc u y*F G Bc r x+F E Bc u x*F G Bc r y

theorem actual_cross_wedge (E G Bc:ℝ):crossWedge E G Bc=Bc*(E+G):=by
  norm_num [crossWedge,F,r,u,v,x,y]
  ring

def Maxwell3 (Q:Fields) (Bc:ℝ) (E:Fin 3→ℝ→ℝ) (t:ℝ):Prop:=
  ∀i:Fin 3,deriv (fun rho=>starElectric (Q.p rho) (Q.w rho) (Q.h rho) (E i rho) Bc) t+
    Bc*((∑j:Fin 3,E j t)-E i t)=0

theorem original_three_Maxwell (Q:Fields) (Bc:ℝ) (E:Fin 3→ℝ→ℝ) (t:ℝ):
    Maxwell3 Q Bc E t ↔
      ∀i:Fin 3,deriv (fun rho=>Q.w rho*E i rho) t=Bc*((∑j:Fin 3,E j t)-E i t):=by
  have H(i:Fin 3):(fun rho=>starElectric (Q.p rho) (Q.w rho) (Q.h rho) (E i rho) Bc)=
     -(fun rho=>Q.w rho*E i rho):=by
    funext rho
    rw [(actual_hodge (Q.hp rho) (Q.hw rho) (Q.h rho) (E i rho) Bc).1]
    change -Q.w rho*E i rho = -(Q.w rho*E i rho)
    ring
  unfold Maxwell3
  simp_rw [H,deriv.neg]
  constructor <;>intro ee i <;>linarith [ee i]

#print axioms same_scalar_source
#print axioms original_three_Einstein
#print axioms original_three_Maxwell
end AdS5CFT4.Gauge.MagneticNull
