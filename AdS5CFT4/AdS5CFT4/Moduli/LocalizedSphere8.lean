import AdS5CFT4.Moduli.D3Newton
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! The local ten-dimensional Schwarzschild comparison needs S⁸,
not the internal S⁵ or the external global S³. Compute its actual
angular measure and the round curvature correction from the local
unit-sphere graph y↦(y,√(1−|y|²)). The graph's induced metric at
its north pole has zero first jet and explicit second jet. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Real Matrix MeasureTheory Metric Set
open scoped BigOperators Topology Matrix

abbrev Ambient9:=EuclideanSpace ℝ (Fin 9)
abbrev Sphere8:=Metric.sphere (0:Ambient9) 1
def sphere8Measure:Measure Sphere8:=(volume:Measure Ambient9).toSphere
theorem sphere8_area:sphere8Measure.real univ=32*π^4/105:=by
  rw [sphere8Measure,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_odd (show Module.finrank ℝ Ambient9=2*4+1 by simp) _ _]
  norm_num [Ambient9,Nat.doubleFactorial]
  rw [ENNReal.toReal_ofReal (by positivity : 0≤π^4*32/945)]
  ring

abbrev Ang(n:ℕ):=Fin n→ℝ
def δ {n:ℕ}(i j:Fin n):ℝ:=if i=j then 1 else 0
def ysq {n:ℕ}(y:Ang n):ℝ:=∑i:Fin n,(y i)^2
def ypath {n:ℕ}(y:Ang n)(k:Fin n)(t:ℝ):Ang n:=fun i=>y i+t*δ k i
def graphMetric {n:ℕ}(y:Ang n)(a b:Fin n):ℝ:=δ a b+y a*y b/(1-ysq y)
def graphJet {n:ℕ}(y:Ang n)(k a b:Fin n):ℝ:=
  (δ k a*y b+y a*δ k b)/(1-ysq y)+y a*y b*(2*y k)/(1-ysq y)^2
def graphSecond {n:ℕ}(k l a b:Fin n):ℝ:=δ k a*δ l b+δ l a*δ k b

theorem ysq_path {n:ℕ}(y:Ang n)(k:Fin n)(t:ℝ):
    ysq (ypath y k t)=ysq y+2*y k*t+t^2:=by
  unfold ysq ypath
  have e(i:Fin n):(y i+t*δ k i)^2=y i^2+(if k=i then 2*y i*t+t^2 else 0):=by
    unfold δ;split_ifs<;>ring
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq',Finset.mem_univ];ring

theorem ysq_jet {n:ℕ}(y:Ang n)(k:Fin n):
    HasDerivAt (fun t=>ysq (ypath y k t)) (2*y k) 0:=by
  have e:(fun t=>ysq (ypath y k t))=fun t=>ysq y+2*y k*t+t^2:=by funext t;exact ysq_path y k t
  rw [e]
  have h:=(((hasDerivAt_id (0:ℝ)).const_mul (2*y k)).const_add (ysq y)).add (hasDerivAt_pow 2 (0:ℝ))
  convert h using 1
  · funext t;simp [Pi.add_apply,id_eq]
  · norm_num

theorem graphMetric_jet {n:ℕ}{y:Ang n}(hp:ysq y<1)(k a b:Fin n):
    HasDerivAt (fun t=>graphMetric (ypath y k t) a b) (graphJet y k a b) 0:=by
  have za(i:Fin n):HasDerivAt (fun t=>ypath y k t i) (δ k i) 0:=by
    simpa [ypath] using ((hasDerivAt_id (0:ℝ)).mul_const (δ k i)).const_add (y i)
  have den:1-ysq (ypath y k 0)≠0:=by rw [ysq_path];norm_num;exact (sub_pos.mpr hp).ne'
  apply ((((za a).mul (za b)).div ((ysq_jet y k).const_sub 1) den).const_add (δ a b)).congr_deriv
  have yz:ypath y k 0=y:=by funext i;simp [ypath]
  simp only [Pi.mul_apply,yz,graphJet]
  field_simp [(sub_pos.mpr hp).ne'];ring

theorem graph_origin {n:ℕ}(a b k:Fin n):graphMetric (0:Ang n) a b=δ a b∧graphJet (0:Ang n) k a b=0:=by
  simp [graphMetric,graphJet,ysq]

theorem graphSecond_actual {n:ℕ}(k l a b:Fin n):
    HasDerivAt (fun t=>graphJet (ypath (0:Ang n) l t) k a b) (graphSecond k l a b) 0:=by
  have yy(t:ℝ):ysq (ypath (0:Ang n) l t)=t^2:=by rw [ysq_path];simp [ysq]
  have eq:(fun t=>graphJet (ypath (0:Ang n) l t) k a b)=
      fun t=>t*graphSecond k l a b/(1-t^2)+2*t^3*δ l a*δ l b*δ l k/(1-t^2)^2:=by
    funext t
    simp only [graphJet,ypath,yy,graphSecond,Pi.zero_apply,zero_add]
    ring
  rw [eq]
  have d:HasDerivAt (fun t:ℝ=>1-t^2) 0 0:=by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).const_sub 1
  have e:HasDerivAt (fun t:ℝ=>2*t^3*δ l a*δ l b*δ l k) 0 0:=by
    simpa using ((((hasDerivAt_pow 3 (0:ℝ)).const_mul 2).mul_const (δ l a)).mul_const (δ l b)).mul_const (δ l k)
  have f:HasDerivAt (fun t:ℝ=>t*graphSecond k l a b) (graphSecond k l a b) 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (graphSecond k l a b)
  have j:=(f.div d (by norm_num)).add (e.div (d.pow 2) (by norm_num))
  convert j using 1 <;>simp

/-- Actual first jet of the induced graph metric agrees with the
ambient graph immersion tangent Gram. The second coordinate derivative
is just the separately verified graphJet derivative above. -/
def graphHeight {n:ℕ}(y:Ang n):ℝ:=sqrt (1-ysq y)
theorem height_jet {n:ℕ}{y:Ang n}(hp:ysq y<1)(k:Fin n):
    HasDerivAt (fun t=>graphHeight (ypath y k t)) (-y k/sqrt (1-ysq y)) 0:=by
  have h:1-ysq (ypath y k 0)≠0:=by rw [ysq_path];norm_num;exact (sub_pos.mpr hp).ne'
  apply (((ysq_jet y k).const_sub 1).sqrt h).congr_deriv
  rw [ysq_path]
  norm_num
  ring
theorem induced_graph_metric {n:ℕ}{y:Ang n}(hp:ysq y<1)(a b:Fin n):
    (∑i:Fin n,δ a i*δ b i)+(-y a/sqrt (1-ysq y))*(-y b/sqrt (1-ysq y))=graphMetric y a b:=by
  have eq:(∑i:Fin n,δ a i*δ b i)=δ a b:=by
    classical
    simp [δ,ite_mul,mul_ite,Finset.sum_ite_eq']
  rw [eq]
  unfold graphMetric
  have s:=sqrt_pos.mpr (sub_pos.mpr hp)
  field_simp [s.ne',(sub_pos.mpr hp).ne']
  rw [sq_sqrt (sub_pos.mpr hp).le]

def intrinsicRicci {n:ℕ}(a b:Fin n):ℝ:=1/2*∑c:Fin n,
  (graphSecond c a c b+graphSecond c b c a-graphSecond c c a b-graphSecond a b c c)
theorem intrinsic_round {n:ℕ}(a b:Fin n):intrinsicRicci a b=((n:ℝ)-1)*δ a b:=by
  classical
  unfold intrinsicRicci graphSecond
  simp only [δ,ite_mul,mul_ite,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq',Finset.sum_ite_eq]
  by_cases h:a=b
  · subst b;simp;ring
  · simp [h,Ne.symm h]

#print axioms sphere8_area
#print axioms induced_graph_metric
#print axioms graphSecond_actual
#print axioms intrinsic_round
end AdS5CFT4.Moduli.Localized
