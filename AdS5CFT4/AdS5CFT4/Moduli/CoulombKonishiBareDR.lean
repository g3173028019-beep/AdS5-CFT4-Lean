import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Moduli.CoulombKonishiOnePointDR
noncomputable section
local notation "γ" => Real.eulerMascheroniConstant

def g1 (a t:ℝ):ℝ:=Gamma (1+a*t)
def g2 (a t:ℝ):ℝ:=Gamma (2+a*t)
def ex (a t:ℝ):ℝ:=exp (a*t)
def pref (t:ℝ):ℝ:=1+t/3
def H (a t:ℝ):ℝ:=pref t*ex a t*g1 1 t/(1-t)
def J (b t:ℝ):ℝ:=pref t*ex b t*(g1 1 t)^2*(g1 (-1) t)^2*g2 (-3) t/(g1 2 t*(g2 (-2) t)^2)
def bareH(a t:ℝ):ℝ:=pref t*ex a t*Gamma (t-1)
def bareJ(b t:ℝ):ℝ:=pref t*ex b t*Gamma t^2*Gamma (1-t)^2*Gamma (2-3*t)/(Gamma (2*t)*Gamma (2-2*t)^2)

theorem actual_lollipop(d:ℝ):16+2-2*(9-d)-2*d=0:=by ring

theorem actual_tadpole_heat{d v:ℝ}(hd:d<2)(hv:0<v):
 (∫ s:ℝ in Ioi 0,s^(-d/2)*exp (-(v^2*s)))=(1/v^2)^(1-d/2)*Gamma (1-d/2):=by
 have A:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1-d/2) (r:=v^2) (by linarith) (by positivity)
 rw [show (1-d/2:ℝ)-1= -d/2 by ring] at A
 exact A

theorem actual_tadpole_pole(a:ℝ){t:ℝ}(ht:0<t)(h1:t<1):bareH a t= -H a t/t:=by
 have B:Gamma t=(t-1)*Gamma (t-1):=by
   rw [←Gamma_add_one (show t-1≠0 by linarith)];congr 1;ring
 have C:Gamma (1+t)=t*Gamma t:=by rw [add_comm (1:ℝ),Gamma_add_one ht.ne']
 unfold bareH H g1
 simp only [one_mul]
 rw [C,B]
 field_simp [ht.ne',show 1-t≠0 by linarith] <;> ring

theorem actual_vacuum_pole(b:ℝ){t:ℝ}(ht:0<t)(h1:t<1/2):bareJ b t=2*J b t/t:=by
 have C:Gamma (1+t)=t*Gamma t:=by rw [add_comm (1:ℝ),Gamma_add_one ht.ne']
 have D:Gamma (1+2*t)=(2*t)*Gamma (2*t):=by rw [add_comm (1:ℝ),Gamma_add_one (by positivity:2*t≠0)]
 have G:Gamma (2*t)≠0:=(Gamma_pos_of_pos (by positivity:0<2*t)).ne'
 have G2:Gamma (2-2*t)≠0:=(Gamma_pos_of_pos (by linarith:0<2-2*t)).ne'
 unfold bareJ J g1 g2
 simp only [one_mul]
 rw [C,D, show (1 + -1*t:ℝ)=1-t by ring, show (2 + -3*t:ℝ)=2-3*t by ring,show (2 + -2*t:ℝ)=2-2*t by ring]
 field_simp [ht.ne',G,G2] <;> ring

#print axioms actual_tadpole_heat
#print axioms actual_tadpole_pole
#print axioms actual_vacuum_pole
end
end AdS5CFT4.Moduli.CoulombKonishiOnePointDR
