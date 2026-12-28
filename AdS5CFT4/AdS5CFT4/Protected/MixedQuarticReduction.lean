import Mathlib.Tactic

/-! Mixed quartic reduction in the chosen tensor basis. See arXiv:0811.2320. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedQuartic

inductive Slot | id | c | ct | s | u | ut deriving DecidableEq
def swap : Slot→Slot | .c=>.ct | .ct=>.c | .u=>.ut | .ut=>.u | i=>i
def den(p:ℝ):ℝ:=(p-1)*p*(p+1)*(p+2)*(p+3)*(p+4)
lemma den_ne{p:ℝ}(hp:2≤p):den p≠0:=by
 unfold den
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (by linarith) (by linarith)) (by linarith)) (by linarith)) (by linarith)) (by linarith)
def mass(p:ℝ):ℝ:=p*(p-4)-4
def sigSlot(p:ℝ):Slot→ℝ | .id=>2 | .c | .ct=>4*p | .s=>4*p*(p-1) | .u | .ut=>p*(p-1)
def sigma(p:ℝ)(i:Slot):ℝ:=7*(p-2)^2*(p+6)^2*sigSlot p i/(32768*den p)

def b1Num(p:ℝ):Slot→ℝ
 | .id=>-4154598-9778848*p+2557080*p^2+3842368*p^3+2099672*p^4+747584*p^5+72436*p^6-15520*p^7-2320*p^8
 | .c=>15766068*p-26840640*p^2-24890064*p^3-14042368*p^4-6850832*p^5-1800848*p^6-306328*p^7-51680*p^8-4640*p^9
 | .ct=>12227124*p-30674496*p^2-22678224*p^3-10355968*p^4-5523728*p^5-1653392*p^6-306328*p^7-51680*p^8-4640*p^9
 | .s=>-73829940*p+63354228*p^2+31719312*p^3-7703120*p^4-4855472*p^5-5440560*p^6-2625160*p^7-546968*p^8-67680*p^9-4640*p^10
 | .u=>-21314445*p+7739229*p^2+9468900*p^3+2699116*p^4+1986388*p^5-45132*p^6-397090*p^7-118886*p^8-16920*p^9-1160*p^10
 | .ut=>-21314445*p+7739229*p^2+9468900*p^3+2699116*p^4+1986388*p^5-45132*p^6-397090*p^7-118886*p^8-16920*p^9-1160*p^10

def b2Num(p:ℝ):Slot→ℝ
 | .id=>-2412774-10069152*p+1661976*p^2+4035904*p^3+2172248*p^4+741536*p^5+70924*p^6-15520*p^7-2320*p^8
 | .c=>7167540*p-39344448*p^2-10705872*p^3+1528448*p^4+364720*p^5-32576*p^6-127336*p^7-48512*p^8-4640*p^9
 | .ct=>24254004*p-23165760*p^2-38230992*p^3-21466240*p^4-11121872*p^5-3298400*p^6-491368*p^7-54848*p^8-4640*p^9
 | .s=>-73774644*p+71252340*p^2+30717072*p^3-13566800*p^4-5940656*p^5-5430768*p^6-2634232*p^7-549992*p^8-67680*p^9-4640*p^10
 | .u=>-31286157*p-6479139*p^2+22595748*p^3+9096940*p^4+5602612*p^5+1044780*p^6-405958*p^7-149162*p^8-18504*p^9-1160*p^10
 | .ut=>-13084557*p+23989725*p^2-3053148*p^3-4787348*p^4-1508876*p^5-1056420*p^6-392758*p^7-90122*p^8-15336*p^9-1160*p^10

def btNum(p:ℝ):Slot→ℝ
 | .id=>-48384+8064*p+24864*p^2-5376*p^3-2016*p^4+168*p^5+42*p^6
 | .c=>1536*p+122624*p^2-11712*p^3-113152*p^4-40896*p^5-3760*p^6+84*p^7
 | .ct=>-96768*p+16128*p^2+49728*p^3-10752*p^4-4032*p^5+336*p^6+84*p^7
 | .s=>-1536*p-219392*p^2+27840*p^3+162880*p^4+30144*p^5-272*p^6+252*p^7+84*p^8
 | .u=>24192*p-28224*p^2-8400*p^3+15120*p^4-1680*p^5-1092*p^6+63*p^7+21*p^8
 | .ut=>24192*p-28224*p^2-8400*p^3+15120*p^4-1680*p^5-1092*p^6+63*p^7+21*p^8

def c1Num(p:ℝ):Slot→ℝ
 | .id=>7147980+26899212*p+16985757*p^2-13435136*p^3-13143972*p^4-7471824*p^5-1900172*p^6+112504*p^7+71646*p^8-3120*p^9-1160*p^10
 | .c=>-53553360*p+48685104*p^2+203418228*p^3+112576768*p^4+63864432*p^5+29953152*p^6+4595536*p^7-73904*p^8-82056*p^9-33120*p^10-4640*p^11
 | .ct=>0
 | .s=>142904424*p+19974528*p^2-227914530*p^3-21668294*p^4+43279688*p^5+22968216*p^6+16668088*p^7+4026888*p^8-82780*p^9-129348*p^10-24560*p^11-2320*p^12
 | .u=>86418996*p+54107328*p^2-88656273*p^3-36437731*p^4-10739036*p^5-9066804*p^6+2398940*p^7+1888452*p^8+146386*p^9-46818*p^10-12280*p^11-1160*p^12
 | .ut=>0
def B1(p:ℝ)(i:Slot):ℝ:=b1Num p i/(589824*den p)
def B2(p:ℝ)(i:Slot):ℝ:=b2Num p i/(2359296*den p)
def BT(p:ℝ)(i:Slot):ℝ:=btNum p i/(16384*den p)
def C1(p:ℝ)(i:Slot):ℝ:=c1Num p i/(1179648*den p)

-- Both integrations by parts relabel one equal-charge pair. They
-- each yield B2 + swapped B2 in the remaining derivative term.
def derivative2(p:ℝ)(i:Slot):ℝ:=B1 p i-2*(B2 p i+B2 p (swap i))
theorem actual_bt{p:ℝ}(hp:2≤p)(i:Slot):derivative2 p i=BT p i:=by
 cases i <;>unfold derivative2 B1 B2 BT b1Num b2Num btNum swap <;>field_simp [den_ne hp] <;>ring

def derivative4(p:ℝ)(i:Slot):ℝ:= -6*(mass p-4)*sigma p i
def derivativeTotal(p:ℝ)(i:Slot):ℝ:=derivative4 p i+derivative2 p i
def correctDerivative:Slot→ℝ | .c=> -1/4 | .s=>1/4 | _=>0
theorem actual_derivative{p:ℝ}(hp:2≤p)(i:Slot):derivativeTotal p i=correctDerivative i:=by
 rw [derivativeTotal,actual_bt hp]
 cases i <;>unfold derivative4 mass sigma sigSlot BT btNum correctDerivative <;>field_simp [den_ne hp] <;>unfold den <;>ring

def scalarTotal(p:ℝ)(i:Slot):ℝ:= -mass p*(mass p-4)*sigma p i-mass p*B2 p i+C1 p i
-- With no derivatives the 12 and 34 swaps can be relabelled in
-- the fully summed action. The two C slots and two Υ slots then
-- contribute to one coefficient in each of their orbits.
def scalarReduced(p:ℝ):Slot→ℝ
 | .id=>scalarTotal p .id | .c=>scalarTotal p .c+scalarTotal p .ct | .ct=>0
 | .s=>scalarTotal p .s | .u=>scalarTotal p .u+scalarTotal p .ut | .ut=>0
def expectedScalar(p:ℝ):Slot→ℝ
 | .id=> -p/8 | .c=>p*(p+6)/8 | .s=>p*(3*p-4)/8 | .u=> -p^2/8 | _=>0
theorem actual_scalar{p:ℝ}(hp:2≤p)(i:Slot):scalarReduced p i=expectedScalar p i:=by
 cases i <;>simp only [scalarReduced,expectedScalar]
 all_goals unfold scalarTotal mass sigma sigSlot B2 C1 b2Num c1Num
 all_goals field_simp [den_ne hp] <;>unfold den <;>ring

 
theorem sign_audit{p:ℝ}(hp:2≤p):derivativeTotal p .s=1/4 ∧ derivativeTotal p .s≠ -1/4:=by
 rw [actual_derivative hp .s];norm_num [correctDerivative]
#print axioms actual_bt
#print axioms actual_derivative
#print axioms actual_scalar
#print axioms sign_audit
end AdS5CFT4.Protected.MixedQuartic
