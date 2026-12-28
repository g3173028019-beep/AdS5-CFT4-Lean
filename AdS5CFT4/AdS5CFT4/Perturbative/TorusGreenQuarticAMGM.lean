import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
/-! Genuine finite four-wave additive-conservation bound.
For each quartet p+q=r+t, the omitted coordinate is fixed by
the other three. AM–GM with four triple products gives a direct
finite ℓ^(4/3)→L^4 estimate, needing neither an assumed infinite
Hausdorff–Young theorem nor a pointwise Green-series claim. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TorusQuartic
open Finset Real

theorem triple_quarter (a b c:ℝ)(ha:0≤a)(hb:0≤b)(hc:0≤c):
    (a^(4/3:ℝ)*b^(4/3:ℝ)*c^(4/3:ℝ))^(1/4:ℝ)=
      a^(1/3:ℝ)*b^(1/3:ℝ)*c^(1/3:ℝ):=by
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ←Real.rpow_mul ha,←Real.rpow_mul hb,←Real.rpow_mul hc]
  norm_num

theorem three_thirds (a:ℝ)(ha:0<a):
    a^(1/3:ℝ)*a^(1/3:ℝ)*a^(1/3:ℝ)=a:=by
  rw [←Real.rpow_add ha,←Real.rpow_add ha]
  norm_num

theorem four_bound (a b c d:ℝ)(ha:0≤a)(hb:0≤b)(hc:0≤c)(hd:0≤d):
    a*b*c*d≤(b^(4/3:ℝ)*c^(4/3:ℝ)*d^(4/3:ℝ)+
      a^(4/3:ℝ)*c^(4/3:ℝ)*d^(4/3:ℝ)+
      a^(4/3:ℝ)*b^(4/3:ℝ)*d^(4/3:ℝ)+
      a^(4/3:ℝ)*b^(4/3:ℝ)*c^(4/3:ℝ))/4:=by
  by_cases A:a=0
  · simp [A];positivity
  by_cases B:b=0
  · simp [B];positivity
  by_cases C:c=0
  · simp [C];positivity
  by_cases D:d=0
  · simp [D];positivity
  let p:=b^(4/3:ℝ)*c^(4/3:ℝ)*d^(4/3:ℝ)
  let q:=a^(4/3:ℝ)*c^(4/3:ℝ)*d^(4/3:ℝ)
  let r:=a^(4/3:ℝ)*b^(4/3:ℝ)*d^(4/3:ℝ)
  let s:=a^(4/3:ℝ)*b^(4/3:ℝ)*c^(4/3:ℝ)
  have H:=Real.geom_mean_le_arith_mean4_weighted
    (w₁:=1/4) (w₂:=1/4) (w₃:=1/4) (w₄:=1/4)
    (p₁:=p) (p₂:=q) (p₃:=r) (p₄:=s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [p];positivity) (by dsimp [q];positivity)
    (by dsimp [r];positivity) (by dsimp [s];positivity) (by norm_num)
  have E:p^(1/4:ℝ)*q^(1/4:ℝ)*r^(1/4:ℝ)*s^(1/4:ℝ)=a*b*c*d:=by
    dsimp [p,q,r,s]
    rw [triple_quarter b c d hb hc hd,triple_quarter a c d ha hc hd,
      triple_quarter a b d ha hb hd,triple_quarter a b c ha hb hc]
    calc
      _=(a^(1/3:ℝ)*a^(1/3:ℝ)*a^(1/3:ℝ))*
        (b^(1/3:ℝ)*b^(1/3:ℝ)*b^(1/3:ℝ))*
        (c^(1/3:ℝ)*c^(1/3:ℝ)*c^(1/3:ℝ))*
        (d^(1/3:ℝ)*d^(1/3:ℝ)*d^(1/3:ℝ)):=by ring
      _=_:=by
        rw [three_thirds _ (lt_of_le_of_ne ha (Ne.symm A)),
          three_thirds _ (lt_of_le_of_ne hb (Ne.symm B)),
          three_thirds _ (lt_of_le_of_ne hc (Ne.symm C)),
          three_thirds _ (lt_of_le_of_ne hd (Ne.symm D))]
  rw [E] at H
  dsimp [p,q,r,s] at H
  linarith

variable {G:Type*}[AddCommGroup G][DecidableEq G]
abbrev Quad(G:Type*) := G×G×G×G
abbrev Triple(G:Type*) := G×G×G

def quartet(s:Finset G):Finset (Quad G):=
  (s.product (s.product (s.product s))).filter
    (fun z=>z.1+z.2.1=z.2.2.1+z.2.2.2)

theorem quartet_mem(s:Finset G)(z:Quad G):
    z∈quartet s ↔ z.1∈s∧z.2.1∈s∧z.2.2.1∈s∧z.2.2.2∈s∧
      z.1+z.2.1=z.2.2.1+z.2.2.2:=by
  rcases z with ⟨p,q,r,t⟩
  simp [quartet,and_assoc]

def dropCoord(i:Fin 4)(z:Quad G):Triple G:=
  ![(z.2.1,z.2.2.1,z.2.2.2),(z.1,z.2.2.1,z.2.2.2),
    (z.1,z.2.1,z.2.2.2),(z.1,z.2.1,z.2.2.1)] i

theorem omit_mem(s:Finset G)(i:Fin 4)(z:Quad G)(hz:z∈quartet s):
    dropCoord i z∈s.product (s.product s):=by
  rcases z with ⟨p,q,r,t⟩
  rw [quartet_mem] at hz
  fin_cases i <;>simp [dropCoord,mem_product,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1]

theorem omit_inj(s:Finset G)(i:Fin 4):
    Set.InjOn (dropCoord i) (quartet s:Set (Quad G)):=by
  intro x hx y hy E
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨a',b',c',d'⟩
  have H:=(quartet_mem s (a,b,c,d)).mp hx
  have K:=(quartet_mem s (a',b',c',d')).mp hy
  have P:a+b=c+d:=H.2.2.2.2
  have Q:a'+b'=c'+d':=K.2.2.2.2
  fin_cases i
  · simp [dropCoord] at E
    obtain ⟨rfl,rfl,rfl⟩:=E
    rw [add_right_cancel (P.trans Q.symm)]
  · simp [dropCoord] at E
    obtain ⟨rfl,rfl,rfl⟩:=E
    rw [add_left_cancel (P.trans Q.symm)]
  · simp [dropCoord] at E
    obtain ⟨rfl,rfl,rfl⟩:=E
    rw [add_right_cancel (P.symm.trans Q)]
  · simp [dropCoord] at E
    obtain ⟨rfl,rfl,rfl⟩:=E
    rw [add_left_cancel (P.symm.trans Q)]

def tripleProduct(a:G→ℝ)(z:Triple G):ℝ:=a z.1*a z.2.1*a z.2.2
def quadProduct(a:G→ℝ)(z:Quad G):ℝ:=a z.1*a z.2.1*a z.2.2.1*a z.2.2.2

theorem omit_sum_bound(s:Finset G)(a:G→ℝ)(ha:∀x,0≤a x)(i:Fin 4):
    (∑ z∈quartet s,tripleProduct a (dropCoord i z))≤(∑ k∈s,a k)^3:=by
  have A:(quartet s).image (dropCoord i)⊆s.product (s.product s):=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hz
    exact omit_mem s i x hx
  rw [←sum_image (omit_inj s i)]
  calc
    _≤∑ z∈s.product (s.product s),tripleProduct a z:=sum_le_sum_of_subset_of_nonneg A (by
      intro z hz hn;unfold tripleProduct;exact mul_nonneg (mul_nonneg (ha _) (ha _)) (ha _))
    _=_:=by
      calc
        (∑ z∈s.product (s.product s),tripleProduct a z)=
            ∑ x∈s,∑ y∈s.product s,tripleProduct a (x,y):=
          Finset.sum_product s (s.product s) _
        _=∑ x∈s,∑ y∈s,∑ w∈s,a x*a y*a w:=by
          apply sum_congr rfl
          intro x hx
          exact Finset.sum_product s s _
        _=_:=by
          simp_rw [←mul_sum,←sum_mul]
          have H:(∑ x∈s,∑ y∈s,a x*a y)=(∑ x∈s,a x)*(∑ x∈s,a x):=by
            simp_rw [mul_sum, sum_mul]
            exact sum_comm
          rw [H]
          ring

theorem actual_quartet_bound(s:Finset G)(a:G→ℝ)(ha:∀x,0≤a x):
    (∑ z∈quartet s,quadProduct a z)≤(∑ k∈s,(a k)^(4/3:ℝ))^3:=by
  let b:G→ℝ:=fun x=>(a x)^(4/3:ℝ)
  have hb(x:G):0≤b x:=rpow_nonneg (ha x) _
  calc
    _≤∑ z∈quartet s,(∑ i:Fin 4,tripleProduct b (dropCoord i z))/4:=by
      apply sum_le_sum
      intro z _
      rcases z with ⟨p,q,r,t⟩
      simpa [quadProduct,tripleProduct,dropCoord,b,Fin.sum_univ_succ,add_assoc] using
        four_bound (a p) (a q) (a r) (a t) (ha _) (ha _) (ha _) (ha _)
    _=(∑ i:Fin 4,∑ z∈quartet s,tripleProduct b (dropCoord i z))/4:=by
      rw [←sum_div,sum_comm]
    _≤(∑ i:Fin 4,(∑ k∈s,b k)^3)/4:=by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact sum_le_sum (fun i _=>omit_sum_bound s b hb i)
    _=_:=by simp [b]

end AdS5CFT4.Perturbative.TorusQuartic
#print axioms AdS5CFT4.Perturbative.TorusQuartic.actual_quartet_bound
