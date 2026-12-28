import AdS5CFT4.Gauge.RNDiracReduction
/-! Specialization to the selected decoupled charge-magnitude 5/2
fermions of maximal 5d gauged supergravity. Physical input:
DeWolfe--Gubser--Rosen, arXiv:1112.3036v2, equations (20)--(24).
The decoupled fermion equation is a top-down input (not a rederivation
of all 48 fermions). Their mostly-minus gamma is iΓ in our mostly-plus
frame; multiplying their equation by −1 fixes the chosen positive-q
branch and Pauli sign. Original Cartan source a_DGR=A_c/(2√3),
where A_c=L A_R is the canonical field of our actual RN background.
No global Fermi-surface location is assumed from a numerical root. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Real AdS5CFT4.Moduli.Charge
def dgrMass(L:ℝ):ℝ:= -1/(2*L)
def dgrCharge:ℝ:=5/(2*sqrt 3)
def dgrPauli(L:ℝ):ℝ:= -L/(4*sqrt 3)
def radiusIR(L:ℝ):ℝ:=L/(2*sqrt 3)
def dgrSource(L AR:ℝ):ℝ:=L*AR/(2*sqrt 3)
theorem original_DGR_Maxwell(f:ℝ): -3*f^2= -(2*sqrt 3*f)^2/4:=by
  have S:(sqrt (3:ℝ))^2=3:=sq_sqrt (by norm_num)
  rw [mul_pow,mul_pow,S];ring
theorem source_conversion {L:ℝ}(lp:0<L)(AR FR:ℝ):
    (5/L)*dgrSource L AR=dgrCharge*AR ∧
      (1/4:ℝ)*dgrSource L FR= -dgrPauli L/2*FR:=by
  unfold dgrSource dgrCharge dgrPauli
  have S:0<sqrt (3:ℝ):=sqrt_pos.mpr (by norm_num)
  constructor <;>field_simp [lp.ne',S.ne'] <;>ring
theorem throat_scale {L:ℝ}(lp:0<L):
    0<radiusIR L ∧ (radiusIR L)^2=ellSq L:=by
  unfold radiusIR ellSq
  have S:0<sqrt (3:ℝ):=sqrt_pos.mpr (by norm_num)
  constructor
  · positivity
  · rw [div_pow,mul_pow,sq_sqrt (by norm_num:0≤(3:ℝ))]
    ring
def dgrMomentum(L H a k:ℝ)(s:Fin 2):ℝ:=helicity s*k-sqrt 3*eIR L H a*H/L^2
def dgrNuSq(L H a k:ℝ)(s:Fin 2):ℝ:=
  discriminant (physicalM (radiusIR L) (dgrMass L)) (dgrCharge*eIR L H a)
    (physicalK (radiusIR L) (H/L) (eIR L H a) (dgrPauli L) k s)
theorem actual_shift {L H:ℝ}(lp:0<L)(hp:0<H)(a k:ℝ)(s:Fin 2):
    physicalK (radiusIR L) (H/L) (eIR L H a) (dgrPauli L) k s=
      (L^2/(2*sqrt 3*H))*dgrMomentum L H a k s:=by
  have S:0<sqrt (3:ℝ):=sqrt_pos.mpr (by norm_num)
  unfold physicalK radiusIR dgrPauli dgrMomentum
  field_simp [lp.ne',hp.ne',S.ne']
  ring
theorem dgr_nu_exact {L H a:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6)(k:ℝ)(s:Fin 2):
    dgrNuSq L H a k s=L^4/(12*H^2)*(dgrMomentum L H a k s)^2-47/144:=by
  have E: (eIR L H a)^2=1/6:=universal_IR_field lp hp ext
  have S:0<sqrt (3:ℝ):=sqrt_pos.mpr (by norm_num)
  have Z:(sqrt (3:ℝ))^2=3:=sq_sqrt (by norm_num)
  have M:physicalM (radiusIR L) (dgrMass L)=-1/(4*sqrt 3):=by
    unfold physicalM radiusIR dgrMass;field_simp [lp.ne',S.ne'] <;>norm_num
  have M2:(physicalM (radiusIR L) (dgrMass L))^2=1/48:=by
    rw [M,div_pow,neg_sq,mul_pow,Z]
    norm_num
  have Q2:(dgrCharge*eIR L H a)^2=25/72:=by
    unfold dgrCharge
    rw [mul_pow,div_pow,mul_pow,Z,E];norm_num
  unfold dgrNuSq discriminant
  rw [M2,Q2,actual_shift lp hp, mul_pow,div_pow,mul_pow,mul_pow,Z]
  ring
theorem dgr_shift_magnitude {L H a:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6):
    (sqrt 3*eIR L H a*H/L^2)^2=H^2/(2*L^4):=by
  rw [div_pow,mul_pow,mul_pow,sq_sqrt (by norm_num:0≤(3:ℝ)),universal_IR_field lp hp ext]
  ring
theorem dgr_candidate_exact {L H a k:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6)(s:Fin 2)
    (K:(dgrMomentum L H a k s)^2=4*H^2/L^4):
    dgrNuSq L H a k s=1/144:=by
  rw [dgr_nu_exact lp hp ext,K];field_simp [lp.ne',hp.ne'];ring
theorem dgr_oscillatory {L H a:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6)(s:Fin 2)(k:ℝ):
    dgrNuSq L H a k s<0 ↔ (dgrMomentum L H a k s)^2<47*H^2/(12*L^4):=by
  rw [dgr_nu_exact lp hp ext]
  constructor
  · intro Q
    have Q' : L^4/(12*H^2)*(dgrMomentum L H a k s)^2<47/144:=by linarith
    have P:0<L^4/(12*H^2):=by positivity
    have R: (dgrMomentum L H a k s)^2<(47/144)/(L^4/(12*H^2)):=(lt_div_iff₀ P).2 (by simpa [mul_comm] using Q')
    convert R using 1 <;>field_simp [lp.ne',hp.ne'] <;>ring
  · intro Q
    have P:0<L^4/(12*H^2):=by positivity
    have T:=mul_lt_mul_of_pos_left Q P
    have R:L^4/(12*H^2)*(47*H^2/(12*L^4))=47/144:=by field_simp [lp.ne',hp.ne'];ring
    rw [R] at T
    linarith
theorem actual_DGR_mode {L H a:ℝ}(lp:0<L)(hp:0<H)(k:ℝ)(s:Fin 2)(ν:ℂ)
    (h:ν^2=(dgrNuSq L H a k s:ℂ)):
    ∃u:V2,u≠0 ∧ ∀Y:Ix→ℝ,0<Y 0→
      spinField (1/2+ν) 0 k (embed s u) Y≠0 ∧
      fullAction (radiusIR L) (H/L) (eIR L H a) (dgrMass L) dgrCharge (dgrPauli L) (1/2+ν) 0 k (embed s u) Y=0:=by
  obtain ⟨u,N,E⟩:=nonzero_eigen _ _ _ ν h
  refine ⟨u,N,?_⟩
  exact physical_indicial_field (throat_scale lp).1 (div_pos hp lp) _ _ _ _ _ _ _ _ N E
#print axioms source_conversion
#print axioms dgr_nu_exact
#print axioms dgr_candidate_exact
#print axioms dgr_oscillatory
#print axioms actual_DGR_mode
end AdS5CFT4.Gauge.RNDirac
