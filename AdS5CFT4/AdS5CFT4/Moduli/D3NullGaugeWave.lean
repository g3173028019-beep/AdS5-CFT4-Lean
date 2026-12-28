import AdS5CFT4.Moduli.D3ProbeQuartic
noncomputable section
namespace AdS5CFT4.Moduli.NullGaugeWave
open Real Matrix
open scoped Matrix

def emBlock(H e b:ℝ):Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ:=
  let c:=(sqrt H)⁻¹
  fromBlocks !![-c,e,0;-e,c,b;0,-b,c] 0 0 !![c]
theorem actual_det {H:ℝ}(hp:0<H)(e b:ℝ):
    -(emBlock H e b).det=(1+H*(b^2-e^2))/H^2:=by
  have sp:=sqrt_pos.mpr hp
  have S:=sq_sqrt hp.le
  simp [emBlock,det_fromBlocks_zero₂₁,det_fin_three,det_fin_one]
  field_simp [sp.ne',hp.ne']
  rw [←S]
  simp only [sqrt_sq sp.le]
  ring

def lag(T H e b:ℝ):ℝ:=T*(H⁻¹-sqrt (-(emBlock H e b).det))
lemma actual_lag {H:ℝ}(hp:0<H)(T e b:ℝ):lag T H e b=T/H*(1-sqrt (1+H*(b^2-e^2))):=by
  rw [lag,actual_det hp,sqrt_div' _ (sq_nonneg H),sqrt_sq hp.le]
  ring
lemma null_lag {H:ℝ}(hp:0<H)(T b:ℝ):lag T H b b=0:=by rw [actual_lag hp];simp

theorem null_electric_jet {H:ℝ}(hp:0<H)(T b:ℝ):HasDerivAt (fun e=>lag T H e b) (T*b) b:=by
  have R:HasDerivAt (fun e:ℝ=>1+H*(b^2-e^2)) (-2*H*b) b:=by
    apply ((((hasDerivAt_const b (b^2)).sub ((hasDerivAt_id b).pow 2)).const_mul H).const_add 1).congr_deriv
    simp only [id_eq];ring
  have S:=((R.sqrt (by simp)).const_sub 1).const_mul (T/H)
  have E:(fun e=>lag T H e b)=fun e=>T/H*(1-sqrt (1+H*(b^2-e^2))):=funext (fun e=>actual_lag hp T e b)
  rw [E]
  apply S.congr_deriv
  simp only [sub_self,mul_zero,add_zero,sqrt_one]
  field_simp [hp.ne'] <;>ring

theorem null_magnetic_jet {H:ℝ}(hp:0<H)(T e:ℝ):HasDerivAt (fun b=>lag T H e b) (-T*e) e:=by
  have R:HasDerivAt (fun b:ℝ=>1+H*(b^2-e^2)) (2*H*e) e:=by
    apply ((((hasDerivAt_id e).pow 2).sub_const (e^2)).const_mul H |>.const_add 1).congr_deriv
    simp only [id_eq];ring
  have S:=((R.sqrt (by simp)).const_sub 1).const_mul (T/H)
  have E:(fun b=>lag T H e b)=fun b=>T/H*(1-sqrt (1+H*(b^2-e^2))):=funext (fun b=>actual_lag hp T e b)
  rw [E]
  apply S.congr_deriv
  simp only [sub_self,mul_zero,add_zero,sqrt_one]
  field_simp [hp.ne'] <;>ring

def electricMomentum(T H e b:ℝ):ℝ:=deriv (fun x=>lag T H x b) e
def magneticMomentum(T H e b:ℝ):ℝ:=deriv (fun x=>lag T H e x) b
def energy(T H e b:ℝ):ℝ:=e*electricMomentum T H e b-lag T H e b
theorem true_null_energy {H:ℝ}(hp:0<H)(T b:ℝ):energy T H b b=T*b^2:=by
  rw [energy,electricMomentum,(null_electric_jet hp T b).deriv,null_lag hp]
  ring

def actualE(a:ℝ→ℝ)(t s:ℝ):ℝ:=deriv (fun u=>a (u-s)) t
def actualB(a:ℝ→ℝ)(t s:ℝ):ℝ:= -deriv (fun u=>a (t-u)) s
lemma actual_wave_fields (a f:ℝ→ℝ)(af:∀z,HasDerivAt a (f z) z)(t s:ℝ):
  actualE a t s=f (t-s) ∧ actualB a t s=f (t-s):=by
  have E:HasDerivAt (fun u=>a (u-s)) (f (t-s)) t:=by
    convert (af (t-s)).comp t ((hasDerivAt_id t).sub_const s) using 1 <;> simp [Function.comp_def]
  have B:HasDerivAt (fun u=>a (t-u)) (-f (t-s)) s:=by
    convert (af (t-s)).comp s ((hasDerivAt_id s).const_sub t) using 1 <;> simp [Function.comp_def]
  rw [actualE,actualB,E.deriv,B.deriv,neg_neg]
  exact ⟨rfl,rfl⟩

theorem actual_profile_Euler {H:ℝ}(hp:0<H)(T:ℝ)(a f df:ℝ→ℝ)(af:∀z,HasDerivAt a (f z) z)
   (ff:∀z,HasDerivAt f (df z) z)(t s:ℝ):
   deriv (fun u=>electricMomentum T H (actualE a u s) (actualB a u s)) t-
      deriv (fun u=>magneticMomentum T H (actualE a t u) (actualB a t u)) s=0:=by
  have E:(fun u=>electricMomentum T H (actualE a u s) (actualB a u s))=fun u=>T*f (u-s):=by
    funext u;rw [(actual_wave_fields a f af u s).1,(actual_wave_fields a f af u s).2,electricMomentum,(null_electric_jet hp T _).deriv]
  have B:(fun u=>magneticMomentum T H (actualE a t u) (actualB a t u))=fun u=> -T*f (t-u):=by
    funext u;rw [(actual_wave_fields a f af t u).1,(actual_wave_fields a f af t u).2,magneticMomentum,(null_magnetic_jet hp T _).deriv]
  have D:HasDerivAt (fun u=>T*f (u-s)) (T*df (t-s)) t:=by
    simpa using ((ff (t-s)).comp t ((hasDerivAt_id t).sub_const s)).const_mul T
  have M:HasDerivAt (fun u=> -T*f (t-u)) (T*df (t-s)) s:=by
    simpa using ((ff (t-s)).comp s ((hasDerivAt_id s).const_sub t)).const_mul (-T)
  rw [E,B,D.deriv,M.deriv,sub_self]

theorem physical_null_energy {gs α H:ℝ}(gp:0<gs)(ap:0<α)(hp:0<H)(F:ℝ):
    energy (Probe4.tension3 gs α) H (stringScale α*F) (stringScale α*F)=F^2/(2*π*gs):=by
  rw [true_null_energy hp]
  unfold Probe4.tension3 stringScale
  field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring
#print axioms actual_det
#print axioms true_null_energy
#print axioms actual_profile_Euler
#print axioms physical_null_energy
end AdS5CFT4.Moduli.NullGaugeWave
