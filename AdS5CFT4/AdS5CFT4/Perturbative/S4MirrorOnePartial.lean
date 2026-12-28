import AdS5CFT4.Perturbative.S4MirrorUniformTower
/-! # Literal Q=1 mirror integral: real partial fractions
The true removed-pole kernel is factored into a fourth power at q²=-1
and two conjugate shifted real-root pairs. Partial fractions are verified
using the measured Baxter root relations, not a residue formula. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Real

def rootU:ℝ:=4*rHi
def rootV:ℝ:=4*rLo
def rpair(u t:ℝ):ℝ:=t^2+(8-2*u)*t+(u+4)^2

theorem UV_sum:rootU+rootV=26/7:=by unfold rootU rootV;linarith [r_sum]
theorem UV_prod:rootU*rootV=27/35:=by unfold rootU rootV;nlinarith [r_prod]
theorem U_pos:0<rootU:=by unfold rootU;linarith [rHi_pos]
theorem V_pos:0<rootV:=by unfold rootV;linarith [rLo_pos]
theorem rootU_eq:(2*aHi)^2=rootU:=by unfold rootU;nlinarith [aHi_sq]
theorem rootV_eq:(2*aLo)^2=rootV:=by unfold rootV;nlinarith [aLo_sq]
theorem pair_shift(q a:ℝ):rpair (a^2) (q^2)=((q-a)^2+4)*((q+a)^2+4):=by unfold rpair;ring
theorem pair_pos {u:ℝ}(H:0≤u)(q:ℝ):0<rpair u (q^2):=by
  rw [←Real.sq_sqrt H,pair_shift]
  positivity

def coeffA(u:ℝ):ℝ:=506278075/6974347968-63093125/2989006272*u
def coeffB(u:ℝ):ℝ:=143761945/2324782656-6320525/332111808*u
def Dpoly(t:ℝ):ℝ:=t^4+60*t^3/7+19998*t^2/245+108404*t/245+1225449/1225
def Cpoly(t:ℝ):ℝ:= -25975/388962*(t+1)^3+3635/9261*(t+1)^2-640/441*(t+1)+64/21
def Npoly(t:ℝ):ℝ:=25/(388962*1225)*(1272775*t^3+2155895*t^2+72752665*t+60105321)

theorem Dpoly_pair(t:ℝ):rpair rootU t*rpair rootV t=Dpoly t:=by
  let u:=rootU
  let v:=rootV
  have E:rpair u t*rpair v t=(u+v)^2*(t^2+8*t+16)+(u+v)*(u*v)*(8-2*t)+
     (u+v)*(-2*t^3-8*t^2+32*t+128)+(u*v)^2+(u*v)*(2*t^2-48*t+32)+t^4+16*t^3+96*t^2+256*t+256:=by
    unfold rpair;ring
  change rpair rootU t*rpair rootV t=_ at E
  dsimp only [u,v] at E
  rw [E,UV_sum,UV_prod]
  unfold Dpoly
  ring

theorem Npoly_pair(t:ℝ):
    (coeffA rootU*t+coeffB rootU)*rpair rootV t+
    (coeffA rootV*t+coeffB rootV)*rpair rootU t=Npoly t:=by
  let u:=rootU
  let v:=rootV
  have E:(coeffA u*t+coeffB u)*rpair v t+(coeffA v*t+coeffB v)*rpair u t=
    (u+v)^2*(506278075*t/6974347968+143761945/2324782656)+
    (u+v)*(u*v)*(-63093125*t/2989006272-6320525/332111808)+
    (u+v)*(-63093125*t^3/2989006272-6969076525*t^2/20923043904-49215415*t/1494503136+18424865/96865944)+
    (u*v)*(63093125*t^2/747251568-4255663075*t/10461521952-497711345/1162391328)+
    506278075*t^3/3487173984+4481510435*t^2/3487173984+1443841985*t/435896748+143761945/72649458:=by
      unfold coeffA coeffB rpair;ring
  dsimp only [u,v] at E
  rw [E,UV_sum,UV_prod]
  unfold Npoly
  ring

theorem central_certificate(t:ℝ):Cpoly t*Dpoly t+Npoly t*(t+1)^4=2359296/1225:=by
  unfold Cpoly Dpoly Npoly
  ring

def pairTerm(u q:ℝ):ℝ:=(coeffA u*q^2+coeffB u)/rpair u (q^2)
def centralTerm(q:ℝ):ℝ:= -25975/388962/(1+q^2)+3635/9261/(1+q^2)^2-
    640/441/(1+q^2)^3+64/21/(1+q^2)^4
def oneReal(q:ℝ):ℝ:=centralTerm q+pairTerm rootU q+pairTerm rootV q

theorem oneReal_fraction(q:ℝ):oneReal q=(2359296/1225)/((q^2+1)^4*rpair rootU (q^2)*rpair rootV (q^2)):=by
  have A:0<q^2+1:=by positivity
  have B:=pair_pos U_pos.le q
  have C:=pair_pos V_pos.le q
  have E:centralTerm q=Cpoly (q^2)/(q^2+1)^4:=by
    unfold centralTerm Cpoly
    field_simp [show 1+q^2≠0 by positivity,A.ne'] <;>ring
  unfold oneReal pairTerm
  rw [E]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 A.ne') B.ne') C.ne')).2
  calc
    _=Cpoly (q^2)*(rpair rootU (q^2)*rpair rootV (q^2))+
      ((coeffA rootU*q^2+coeffB rootU)*rpair rootV (q^2)+
       (coeffA rootV*q^2+coeffB rootV)*rpair rootU (q^2))*(q^2+1)^4:=by
        field_simp [A.ne',B.ne',C.ne'] <;>ring
    _=_:=by rw [Dpoly_pair,Npoly_pair,central_certificate]

theorem P_pair(z:ℂ):P z=(35/12)*(z^2-(rHi:ℂ))*(z^2-(rLo:ℂ)):=by
  rw [P_measured,Q4_factor,←show (aHi:ℂ)^2=(rHi:ℂ) by exact_mod_cast aHi_sq,
    ←show (aLo:ℂ)^2=(rLo:ℂ) by exact_mod_cast aLo_sq]
  ring

theorem shifted_product(q:ℝ):P ((q:ℂ)/2+I)*P ((q:ℂ)/2-I)=
    ((1225/36864*rpair rootU (q^2)*rpair rootV (q^2):ℝ):ℂ):=by
  rw [P_pair,P_pair]
  unfold rpair rootU rootV
  push_cast
  ring_nf
  simp only [I_sq,show I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,I_sq];norm_num,
    show I^6= -1 by rw [show (6:ℕ)=2*3 by decide,pow_mul,I_sq];norm_num,
    show I^8=1 by rw [show (8:ℕ)=2*4 by decide,pow_mul,I_sq];norm_num]
  ring

theorem one_kernel_real(q:ℝ):oneKernel (q:ℂ)=(oneReal q:ℂ):=by
  rw [oneKernel,oneReal_fraction,mul_assoc,shifted_product]
  unfold D
  push_cast
  have A:(q:ℂ)^2+1≠0:=by
    exact_mod_cast (show q^2+1≠0 by positivity)
  have B:(rpair rootU (q^2):ℂ)≠0:=by exact_mod_cast (pair_pos U_pos.le q).ne'
  have C:(rpair rootV (q^2):ℂ)≠0:=by exact_mod_cast (pair_pos V_pos.le q).ne'
  field_simp [A,B,C] <;>ring

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.one_kernel_real
