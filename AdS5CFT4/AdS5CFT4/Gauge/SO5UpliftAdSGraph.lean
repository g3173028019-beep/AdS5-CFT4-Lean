import AdS5CFT4.Gauge.SO5UpliftIntrinsic
/-! Genuine signed Lorentz quadric graph for the external AdS5 normal
point. The ambient metric has a second timelike direction, and
height sqrt(R²+η(y,y)) imposes ambient norm −R². The physical induced
metric and actual first/second coordinate derivatives give precisely
the signed-quadric jets used in the all-block warped Ricci calculation.
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open AdS5CFT4.Moduli.Localized Real
open scoped BigOperators
def signedQ(y:Ang 5):ℝ:=∑i,eta i*(y i)^2
def signedMetric(K:ℝ)(y:Ang 5)(i j:Fin 5):ℝ:=
  eta i*δ i j+K*eta i*eta j*(y i*y j)/(1-K*signedQ y)
def signedJet(K:ℝ)(y:Ang 5)(k i j:Fin 5):ℝ:=
  K*eta i*eta j*((δ k i*y j+y i*δ k j)/(1-K*signedQ y)+
    y i*y j*(2*K*eta k*y k)/(1-K*signedQ y)^2)
theorem signedQ_axis(y:Ang 5)(k:Fin 5)(t:ℝ):
    signedQ (ypath y k t)=signedQ y+eta k*(2*y k*t+t^2):=by
  unfold signedQ ypath
  have e(i:Fin 5):eta i*(y i+t*δ k i)^2=eta i*(y i)^2+
      (if k=i then eta i*(2*y i*t+t^2) else 0):=by
    unfold δ;split_ifs<;>ring
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',Finset.mem_univ]
theorem signedQ_jet(y:Ang 5)(k:Fin 5):
    HasDerivAt (fun t=>signedQ (ypath y k t)) (2*eta k*y k) 0:=by
  simp_rw [signedQ_axis]
  have h:=(((hasDerivAt_id (0:ℝ)).const_mul (2*y k)).add (hasDerivAt_pow 2 (0:ℝ))).const_mul (eta k)
  convert h.const_add (signedQ y) using 1
  · funext t;rfl
  · norm_num;ring
theorem path_zero(y:Ang 5)(k:Fin 5):ypath y k 0=y:=by funext i;simp [ypath]
theorem path_jet(y:Ang 5)(k i:Fin 5):HasDerivAt (fun t=>ypath y k t i) (δ k i) 0:=by
  simpa [ypath] using (((hasDerivAt_id (0:ℝ)).mul_const (δ k i)).const_add (y i))
theorem metric_actual_jet(K:ℝ)(y:Ang 5)(hp:0<1-K*signedQ y)(k i j:Fin 5):
    HasDerivAt (fun t=>signedMetric K (ypath y k t) i j) (signedJet K y k i j) 0:=by
  unfold signedMetric signedJet
  have D:=((signedQ_jet y k).const_mul K).const_sub 1
  have E:(fun t=>1-K*signedQ (ypath y k t)) 0≠0:=by simpa only [path_zero] using hp.ne'
  apply (((((path_jet y k i).mul (path_jet y k j)).const_mul (K*eta i*eta j)).div D E).const_add
    (eta i*δ i j)).congr_deriv
  simp only [Pi.mul_apply,path_zero]
  field_simp [hp.ne'];ring

theorem metric_origin(K:ℝ)(k i j:Fin 5):
    signedMetric K 0 i j=eta i*δ i j ∧ signedJet K 0 k i j=0:=by
  simp [signedMetric,signedJet,signedQ]
theorem metric_actual_second(K:ℝ)(k l i j:Fin 5):
    HasDerivAt (fun t=>signedJet K (ypath (0:Ang 5) l t) k i j)
      (baseSecond K (.x l) (.x k) (.x i) (.x j)) 0:=by
  have eq:(fun t=>signedJet K (ypath (0:Ang 5) l t) k i j)=
    fun t=>K*eta i*eta j*(t*graphSecond k l i j/(1-K*eta l*t^2)+
      (2*K*eta k*δ l i*δ l j*δ l k)*t^3/(1-K*eta l*t^2)^2):=by
    funext t
    simp only [signedJet,signedQ_axis,ypath,Pi.zero_apply,zero_add,zero_mul,add_zero,graphSecond]
    have Z:signedQ (0:Ang 5)=0:=by simp [signedQ]
    rw [Z,zero_add]
    ring
  rw [eq]
  have d:HasDerivAt (fun t:ℝ=>1-K*eta l*t^2) 0 0:=by
    simpa using ((hasDerivAt_pow 2 (0:ℝ)).const_mul (K*eta l)).const_sub 1
  have e:HasDerivAt (fun t:ℝ=>(2*K*eta k*δ l i*δ l j*δ l k)*t^3) 0 0:=by
    simpa using (hasDerivAt_pow 3 (0:ℝ)).const_mul (2*K*eta k*δ l i*δ l j*δ l k)
  have f:HasDerivAt (fun t:ℝ=>t*graphSecond k l i j) (graphSecond k l i j) 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (graphSecond k l i j)
  have h:=((f.div d (by norm_num)).add (e.div (d.pow 2) (by norm_num))).const_mul (K*eta i*eta j)
  apply h.congr_deriv
  simp [baseSecond]

def height(K:ℝ)(y:Ang 5):ℝ:=sqrt (-1/K+signedQ y)
theorem height_actual_jet {K:ℝ}(y:Ang 5)(hp:0< -1/K+signedQ y)(k:Fin 5):
    HasDerivAt (fun t=>height K (ypath y k t)) (eta k*y k/height K y) 0:=by
  unfold height
  apply (((signedQ_jet y k).const_add (-1/K)).sqrt (by simpa only [path_zero] using hp.ne')).congr_deriv
  rw [path_zero];ring
theorem induced_signed_metric {K:ℝ}(hK:K<0)(y:Ang 5)(hp:0< -1/K+signedQ y)(i j:Fin 5):
    (∑k:Fin 5,eta k*δ i k*δ j k)-(eta i*y i/height K y)*(eta j*y j/height K y)=
      signedMetric K y i j:=by
  have E:(∑k:Fin 5,eta k*δ i k*δ j k)=eta i*δ i j:=by
    simp [δ,ite_mul,mul_ite,Finset.sum_ite_eq'];split_ifs <;>simp_all
  have H:height K y^2= -1/K+signedQ y:=sq_sqrt hp.le
  have h:height K y≠0:=(sqrt_pos.2 hp).ne'
  have D:1-K*signedQ y≠0:=by
    have q:1-K*signedQ y=(-K)*(-1/K+signedQ y):=by field_simp [hK.ne];ring
    rw [q];exact mul_ne_zero (neg_ne_zero.mpr hK.ne) hp.ne'
  rw [E,signedMetric]
  field_simp [h,D]
  rw [H]
  field_simp [hK.ne]
  <;>ring
#print axioms metric_actual_second
#print axioms induced_signed_metric
end AdS5CFT4.Gauge.SO5Uplift
