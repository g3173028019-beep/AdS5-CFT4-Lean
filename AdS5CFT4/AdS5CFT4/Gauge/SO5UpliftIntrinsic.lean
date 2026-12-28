import AdS5CFT4.Gauge.SO5UpliftWarpRadial
/-! Intrinsic base curvature contributions in normal coordinates.
All first base metric jets vanish; the second tangential jets are
those of the independent signed quadric and round S4. The warp
weights multiply the latter and cancel against the same inverse.
The actual base curvature is known from the signed-quadric Gauss
calculation (Moduli.D3QuadricCurvature), not a flat base assumption.
This lemma uses that normal-coordinate setup explicitly. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open AdS5CFT4.Moduli.Localized Ix Real Set
open scoped BigOperators

def baseSecond (K:ℝ)(l k i j:Ix):ℝ:=match l,k,i,j with
  | x l,x k,x i,x j=> K*eta i*eta j*graphSecond k l i j
  | s l,s k,s i,s j=>graphSecond k l i j
  | _,_,_,_=>0
def rawSecond(A C K:ℝ)(l k i j:Ix):ℝ:=match l,k,i,j with
  | x l,x k,x i,x j=>E A*baseSecond K (x l) (x k) (x i) (x j)
  | s l,s k,s i,s j=>E C*baseSecond K (s l) (s k) (s i) (s j)
  | _,_,_,_=>0
def baseGammaD(A B C K:ℝ)(l k i j:Ix):ℝ:=
  sum10 (fun p=>ginv A B C k p/2*(rawSecond A C K l i p j+
    rawSecond A C K l j p i-rawSecond A C K l p i j))
def intrinsicGammaD(K:ℝ)(l k i j:Ix):ℝ:=match l,k,i,j with
  | x l,x k,x i,x j=>eta k*(baseSecond K (x l) (x i) (x k) (x j)+
    baseSecond K (x l) (x j) (x k) (x i)-baseSecond K (x l) (x k) (x i) (x j))/2
  | s l,s k,s i,s j=>(graphSecond i l k j+graphSecond j l k i-graphSecond k l i j)/2
  | _,_,_,_=>0
theorem actual_base_GammaD(A B C K:ℝ)(l k i j:Ix):
    baseGammaD A B C K l k i j=intrinsicGammaD K l k i j:=by
  unfold baseGammaD
  cases l<;>cases k<;>cases i<;>cases j<;>simp [rawSecond,baseSecond,intrinsicGammaD,ginv,sum10,δ,
    ite_mul,mul_ite,ite_div,Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals field_simp [(Epos A).ne',(Epos C).ne'] <;>ring

def ricciBase(A B C K:ℝ)(i j:Ix):ℝ:=
  sum10 (fun k=>baseGammaD A B C K k k i j-baseGammaD A B C K j k i k)
def intrinsicComponents(K:ℝ):Ix→Ix→ℝ
  | x i,x j=>4*K*eta i*δ i j
  | s i,s j=>3*δ i j
  | _,_=>0
theorem actual_base_Ricci(A B C K:ℝ)(i j:Ix):
    ricciBase A B C K i j=intrinsicComponents K i j:=by
  unfold ricciBase
  simp only [actual_base_GammaD]
  cases i<;>cases j<;>simp [sum10,intrinsicGammaD,intrinsicComponents]
  · rename_i i j
    fin_cases i <;>fin_cases j<;>
       norm_num [baseSecond,graphSecond,eta,δ,Fin.sum_univ_succ] <;>ring
  · rename_i i j
    have e:=intrinsic_round i j
    norm_num at e
    rw [←e]
    unfold intrinsicRicci
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold graphSecond
    ring

/-- At the common normal point, the full Ricci coordinate expression
has the radial original derivative and base derivative contractions.
The only nonzero first jets are radial. Cross radial-base derivatives
contain vanishing base first jets. Hence no omitted mixed Christoffel
products or off-block curvature. -/
def fullRicci(A B C:ℝ→ℝ)(K t:ℝ)(i j:Ix):ℝ:=
  sum10 (fun k=>part k (fun u=>connection A B C u k i j) t+
      baseGammaD (A t) (B t) (C t) K k k i j-
      (part j (fun u=>connection A B C u k i k) t+baseGammaD (A t) (B t) (C t) K j k i k)+
      sum10 (fun l=>connection A B C t k k l*connection A B C t l i j-
         connection A B C t k j l*connection A B C t l i k))
theorem fullRicci_split(A B C:ℝ→ℝ)(K t:ℝ)(i j:Ix):
    fullRicci A B C K t i j=ricciRadial A B C t i j+ricciBase (A t) (B t) (C t) K i j:=by
  unfold fullRicci ricciRadial ricciBase sum10
  -- reorganize all blocks before discharging the pointwise elementary identity
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring
#print axioms actual_base_GammaD
#print axioms actual_base_Ricci
#print axioms fullRicci_split
end AdS5CFT4.Gauge.SO5Uplift
