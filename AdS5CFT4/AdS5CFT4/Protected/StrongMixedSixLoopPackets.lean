import AdS5CFT4.Protected.StrongMixedSixLoop
import AdS5CFT4.SUSY.TwistSixLogPackets
noncomputable section
namespace AdS5CFT4.Protected.StrongMixedSixLoop
open Real Finset
open AdS5CFT4.SUSY.MixedCut AdS5CFT4.SUSY.TwistFour AdS5CFT4.SUSY.OneLoopLC
lemma hstep5(n:ℕ):H (n+5)=H (n+4)+1/(n+5:ℝ):=by rw [show n+5=n+4+1 by omega,H];push_cast;ring
lemma hstep6(n:ℕ):H (n+6)=H (n+5)+1/(n+6:ℝ):=by rw [show n+6=n+5+1 by omega,H];push_cast;ring
lemma hstep7(n:ℕ):H (n+7)=H (n+6)+1/(n+7:ℝ):=by rw [show n+7=n+6+1 by omega,H];push_cast;ring
lemma split23(n:ℕ):cf23 n=piece 1620 (-675) 2700 (n+5)+piece (-15390) 3240 (-16200) (n+6)+piece 32400 (-3240) 16200 (n+7)+piece (-18900) 0 0 (n+8):=by
 unfold cf23 tE tH piece c2 c1 cD
 rw [show n+5-1=n+4 by omega,show n+6-1=n+5 by omega,show n+7-1=n+6 by omega,show n+8-1=n+7 by omega,hstep7,hstep6,hstep5];push_cast;field_simp;ring
lemma split33(n:ℕ):cf33 n=45/2+piece (-9045/2) (-315) (-6750) (n+5)+piece 44145 2700 40500 (n+6)+piece (-95175) (-2700) (-40500) (n+7)+piece 56700 0 0 (n+8):=by
 unfold cf33 tE tH piece c2 c1 cD
 rw [first_source,show n+5-1=n+4 by omega,show n+6-1=n+5 by omega,show n+7-1=n+6 by omega,show n+8-1=n+7 by omega,hstep7,hstep6,hstep5];push_cast;field_simp;ring

def closed23(z:ℝ):ℝ:=tail 5 1620 (-675) 2700 z+tail 6 (-15390) 3240 (-16200) z+tail 7 32400 (-3240) 16200 z+tail 8 (-18900) 0 0 z
def closed33(z:ℝ):ℝ:=(45/2)*z^8/(1-z)+tail 5 (-9045/2) (-315) (-6750) z+tail 6 44145 2700 40500 z+tail 7 (-95175) (-2700) (-40500) z+tail 8 56700 0 0 z

theorem actual_closed23{z:ℝ}(p:0≤z)(h:z<1):z^8*sum23 z=closed23 z:=by
 have R:=((actual_two_three p h).2.mul_left (z^8))
 apply R.unique
 apply ((((packet p h (j:=5) (by decide) 1620 (-675) 2700).add (packet p h (j:=6) (by decide) (-15390) 3240 (-16200))).add (packet p h (j:=7) (by decide) 32400 (-3240) 16200)).add (packet p h (j:=8) (by decide) (-18900) 0 0)).congr_fun
 intro n;rw [split23];ring

theorem actual_closed33{z:ℝ}(p:0≤z)(h:z<1):z^8*sum33 z=closed33 z:=by
 have R:=((actual_three_three p h).2.mul_left (z^8))
 have G:HasSum (fun n:ℕ=>z^8*(z^n*(45/2:ℝ))) ((45/2)*z^8/(1-z)):=by
  convert ((hasSum_geometric_of_lt_one p h).mul_left ((45/2:ℝ)*z^8)) using 1 <;> first | (funext n <;> ring) | (rw [div_eq_mul_inv] <;> ring)
 apply R.unique
 apply ((((G.add (packet p h (j:=5) (by decide) (-9045/2) (-315) (-6750))).add (packet p h (j:=6) (by decide) 44145 2700 40500)).add (packet p h (j:=7) (by decide) (-95175) (-2700) (-40500))).add (packet p h (j:=8) (by decide) 56700 0 0)).congr_fun
 intro n;rw [split33];ring

def A23(z:ℝ):ℝ:=1620*z^3-15390*z^2+32400*z-18900
def A33(z:ℝ):ℝ:=(-9045/2)*z^3+44145*z^2-95175*z+56700
def B23(z:ℝ):ℝ:= -675*z^3+3240*z^2-3240*z
def B33(z:ℝ):ℝ:= -315*z^3+2700*z^2-2700*z
def C23(z:ℝ):ℝ:=2700*z^3-16200*z^2+16200*z
def C33(z:ℝ):ℝ:= -6750*z^3+40500*z^2-40500*z
def subtract(j:ℕ)(a b c z:ℝ):ℝ:=z^(8-j)*(a*pfx c2 j z+b*pfx c1 j z+c*pfx cD j z)
def poly23(z:ℝ):ℝ:= -(subtract 5 1620 (-675) 2700 z+subtract 6 (-15390) 3240 (-16200) z+subtract 7 32400 (-3240) 16200 z+subtract 8 (-18900) 0 0 z)
def poly33(z:ℝ):ℝ:= -(subtract 5 (-9045/2) (-315) (-6750) z+subtract 6 44145 2700 40500 z+subtract 7 (-95175) (-2700) (-40500) z+subtract 8 56700 0 0 z)
lemma packed23(z:ℝ):closed23 z=A23 z*(L z)^2+B23 z*L z+C23 z*dil z+poly23 z:=by norm_num [closed23,tail,A23,B23,C23,poly23,subtract];ring
lemma packed33(z:ℝ):closed33 z=A33 z*(L z)^2+B33 z*L z+C33 z*dil z+poly33 z+(45/2)*z^8/(1-z):=by norm_num [closed33,tail,A33,B33,C33,poly33,subtract];ring
lemma crossed_poly(v:ℝ):A23 (1-v)= -1620*v^3-10530*v^2-6480*v-270 ∧ A33 (1-v)=(9045*v^3+61155*v^2+40905*v+2295)/2:=by unfold A23 A33;constructor <;>ring
/-- Actual original crossed representation via historical Euler
reflection (dil_reflect from TwistSixRegularPieces), supplied explicitly
instead of restoring its further cold analytic dependencies. -/
theorem crossed23{v c:ℝ}(hv:0<v)(h1:v<1)(reflection:dil (1-v)=c-dil v-log v*log (1-v)):
 (1-v)^8*sum23 (1-v)=A23 (1-v)*(log v)^2+(-B23 (1-v)-C23 (1-v)*log (1-v))*log v+(poly23 (1-v)+C23 (1-v)*(c-dil v)):=by
 rw [actual_closed23 (sub_nonneg.mpr h1.le) (by linarith),packed23,reflection,show L (1-v)= -log v by unfold L;congr 1;ring];ring
theorem crossed33{v c:ℝ}(hv:0<v)(h1:v<1)(reflection:dil (1-v)=c-dil v-log v*log (1-v)):
 (1-v)^8*sum33 (1-v)=A33 (1-v)*(log v)^2+(-B33 (1-v)-C33 (1-v)*log (1-v))*log v+(poly33 (1-v)+C33 (1-v)*(c-dil v))+(45/2)*(1-v)^8/v:=by
 rw [actual_closed33 (sub_nonneg.mpr h1.le) (by linarith),packed33,reflection,show L (1-v)= -log v by unfold L;congr 1;ring,show 1-(1-v)=v by ring];ring
#print axioms split23
#print axioms split33
#print axioms actual_closed23
#print axioms actual_closed33
#print axioms crossed23
#print axioms crossed33
end AdS5CFT4.Protected.StrongMixedSixLoop
