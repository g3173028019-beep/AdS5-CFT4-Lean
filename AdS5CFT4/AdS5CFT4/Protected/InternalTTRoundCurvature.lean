import AdS5CFT4.Protected.InternalTTKillingCovariant
/-! Genuine round stereographic Riemann tensor from the actual
metric connection: the derivative part alone is not enough;
the two quadratic connection contractions are explicitly
included and cancel all nonconstant curvature terms. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm

def linConn(i j k:Idx)(y:Chart):ℂ:=delta j k*zc i y+delta i k*zc j y-delta i j*zc k y
def linPart(i j k a:Idx):ℂ:=delta j k*delta i a+delta i k*delta j a-delta i j*delta k a

lemma lin_smooth(i j k:Idx)(y:Chart):DifferentiableAt ℝ (linConn i j k) y:=by
 unfold linConn
 exact (((smooth_zc i y).const_mul _).add ((smooth_zc j y).const_mul _)).sub ((smooth_zc k y).const_mul _)
lemma lin_pd(i j k a:Idx)(y:Chart):partDeriv (linConn i j k) y a=linPart i j k a:=by
 unfold linConn linPart
 rw [pd_sub (fun x=>delta j k*zc i x+delta i k*zc j x) (fun x=>delta i j*zc k x) y a
   (((smooth_zc i y).const_mul _).add ((smooth_zc j y).const_mul _)) ((smooth_zc k y).const_mul _),
   pd_add (fun x=>delta j k*zc i x) (fun x=>delta i k*zc j x) y a ((smooth_zc i y).const_mul _) ((smooth_zc j y).const_mul _),
   pd_const _ _ _ _ (smooth_zc i y),pd_const _ _ _ _ (smooth_zc j y),pd_const _ _ _ _ (smooth_zc k y),pd_zc,pd_zc,pd_zc]
 rfl

lemma conn_lin(i j k:Idx)(y:Chart):conn i j k y= -2*invPower 1 y*linConn i j k y:=rfl
lemma conn_pd(i j k a:Idx)(y:Chart):
 partDeriv (conn i j k) y a=4*zc a y*invPower 2 y*linConn i j k y-
 2*invPower 1 y*linPart i j k a:=by
 rw [show conn i j k=(fun x=>(-2:ℂ)*invPower 1 x*linConn i j k x) by funext x;exact conn_lin i j k x]
 rw [pd_mul (fun x=>(-2:ℂ)*invPower 1 x) (linConn i j k) y a
   ((smooth_inv 1 y).const_mul _) (lin_smooth i j k y),
   pd_const _ _ _ _ (smooth_inv 1 y),pd_invPower,lin_pd]
 norm_num
 ring

lemma y_lin(i j:Idx)(y:Chart):
 (∑k:Idx,zc k y*linConn i j k y)=2*zc i y*zc j y-delta i j*(denominator y-1):=by
 have E(k:Idx):zc k y*linConn i j k y=
  zc i y*(delta j k*zc k y)+zc j y*(delta i k*zc k y)-delta i j*zc k y^2:=by unfold linConn;ring
 simp_rw [E,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_delta,coord_sq]
 ring

lemma lin_product(p i a b:Idx)(y:Chart):
 (∑k:Idx,linConn a k p y*linConn b i k y)=
 zc a y*linConn b i p y+delta a p*(2*zc b y*zc i y-delta b i*(denominator y-1))-
 zc p y*linConn b i a y:=by
 have E(k:Idx):linConn a k p y*linConn b i k y=
  zc a y*(delta p k*linConn b i k y)+delta a p*(zc k y*linConn b i k y)-
    zc p y*(delta a k*linConn b i k y):=by
   unfold linConn
   rw [delta_symm k p]
   ring
 simp_rw [E,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_delta,y_lin]

lemma conn_product(p i a b:Idx)(y:Chart):
 (∑k:Idx,conn a k p y*conn b i k y)=
 4*invPower 2 y*(zc a y*linConn b i p y+delta a p*
   (2*zc b y*zc i y-delta b i*(denominator y-1))-zc p y*linConn b i a y):=by
 simp_rw [conn_lin]
 have E(k:Idx):(-2*invPower 1 y*linConn a k p y)*(-2*invPower 1 y*linConn b i k y)=
  4*invPower 2 y*(linConn a k p y*linConn b i k y):=by unfold invPower;ring
 simp_rw [E,←mul_sum]
 rw [lin_product]

def chartRiemann(p i a b:Idx)(y:Chart):ℂ:=
 partDeriv (conn b i p) y a-partDeriv (conn a i p) y b+
 ∑k:Idx,(conn a k p y*conn b i k y-conn b k p y*conn a i k y)

theorem actual_round_Riemann(p i a b:Idx)(y:Chart):
 chartRiemann p i a b y=4*invPower 2 y*(delta p a*delta i b-delta p b*delta i a):=by
 unfold chartRiemann
 rw [conn_pd,conn_pd,sum_sub_distrib,conn_product,conn_product]
 unfold linPart linConn
 rw [delta_symm b a,delta_symm i p,delta_symm b p,delta_symm a p,delta_symm b i,delta_symm a i]
 unfold invPower
 field_simp [den_ne y]
 ring

theorem actual_constant_curvature{L:ℝ}(hL:0<L)(p i a b:Idx)(y:Chart):
 chartRiemann p i a b y=(delta p a*metric L i b y-delta p b*metric L i a y)/(L:ℂ)^2:=by
 rw [actual_round_Riemann]
 unfold metric
 have Z:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 field_simp [Z] <;>ring

#print axioms actual_round_Riemann
#print axioms actual_constant_curvature
end AdS5CFT4.Protected.KK.InternalTT
