import AdS5CFT4.Gauge.TwistedMagneticField
/-! Original local Maxwell and Bianchi rows in the curved product;
ordinary partials and actual five-dimensional connection are used, not
merely a constant map on the transverse plane. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic
open Matrix Real Filter Set
open scoped BigOperators Topology
def maxwell (l H W r y L a:ℝ)(j:I):ℝ:=∑i:I,(
  pdir i (fun s t=>upF l H W s t L a i j) r y+
  ∑k:I,(conn l H W r y i i k*upF l H W r y L a k j+
         conn l H W r y j i k*upF l H W r y L a i k))
theorem partial_upF {W y:ℝ}(hw:0<W)(hy:0<y)(l H r L a:ℝ)(i j k:I):
    pdir i (fun s t=>upF l H W s t L a j k) r y=
      pdir i (fun _ t=>raisedClosed W t L a j k) r y:=by
  rcases i with i|i
  · unfold pdir MagneticBTZ.dx
    simp_rw [actual_raised hw hy]
  · unfold pdir dy
    have eq:(fun t=>upF l H W r t L a j k)=ᶠ[𝓝 y](fun t=>raisedClosed W t L a j k):=
      (eventually_gt_nhds hy).mono (fun t ht=>actual_raised hw ht l H r L a j k)
    rw [eq.deriv_eq]

theorem maxwell_actual {W y:ℝ}(hw:0<W)(hy:0<y)(l H r L a:ℝ)(j:I):
    maxwell l H W r y L a j=0:=by
  unfold maxwell
  simp_rw [partial_upF hw hy,actual_raised hw hy,actual_product_connection]
  rcases j with j|j
  · simp [Fintype.sum_sum_type,pdir,MagneticBTZ.dx,dy,raisedClosed,extC]
  · have D:HasDerivAt (fun t:ℝ=>-(L*a)*t^2/W^2) (-(L*a)*2*y/W^2) y:=by
      apply ((((hasDerivAt_id' y).pow 2).const_mul (-(L*a))).div_const (W^2)).congr_deriv
      ring
    have jet (i j:P):HasDerivAt (fun t=>raisedClosed W t L a (.inr i) (.inr j))
        (-(L*a)*2*y/W^2*eps i j) y:=D.mul_const _
    simp only [Fintype.sum_sum_type,pdir,MagneticBTZ.dx,dy,raisedClosed,extC,mul_zero,zero_mul,
      add_zero,zero_add,deriv_const,Finset.sum_const_zero]
    simp_rw [actual_connection hw hy]
    fin_cases j <;>norm_num [Fin.sum_univ_two,sym,eps]
    all_goals try rw [show (fun t:ℝ=> -(L*a)*t^2/W^2*(-1))=fun t=> -(-(L*a)*t^2/W^2) by funext t;ring,D.neg.deriv]
    all_goals try rw [show (fun t:ℝ=> -(L*a)*t^2/W^2*1)=fun t=> -(L*a)*t^2/W^2 by funext t;ring,D.deriv]
    all_goals try simp [D.deriv]
    all_goals field_simp [hy.ne',hw.ne'] <;>ring

def exteriorD (L a r y:ℝ)(i j k:I):ℝ:=
    pdir i (fun _ t=>F L a t j k) r y+
    pdir j (fun _ t=>F L a t k i) r y+
    pdir k (fun _ t=>F L a t i j) r y
theorem Bianchi_actual (L a r y:ℝ)(i j k:I):
    exteriorD L a r y i j k=0:=by
  rcases i with i|i <;>rcases j with j|j <;>rcases k with k|k <;>
    simp [exteriorD,pdir,MagneticBTZ.dx,dy,F]
  fin_cases i <;>fin_cases j <;>fin_cases k <;>norm_num [eps] <;>
    simp [show (fun t:ℝ=> -L*a/t^2*(-1))=fun t=> -(-L*a/t^2) by funext t;ring,
      deriv.neg] <;>ring
#print axioms maxwell_actual
#print axioms Bianchi_actual
end AdS5CFT4.Gauge.TwistedMagnetic
