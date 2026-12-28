import AdS5CFT4.SUSY.RChannelTreeMellinCross

/-! Concrete harmonic projection and 6×6 exchange of all
actual p=2 tree Mellin channels. All six original source
coefficients were independently measured by Protected;
the denominator-cleared numerator makes their physical
pair covariance explicit. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Protected.MixedQuartic

def channelRead(p l r q s t:ℝ):Label→ℝ
 | (0,0)=> -p/2-l/12-r/12-q/40-s/120-t/40
 | (1,0)=> l/12-r/12+q/24-t/24
 | (1,1)=> -l/12-r/12-q/20-s/120-t/20
 | (2,0)=> -q/60+s/120-t/60
 | (2,1)=> q/40-t/40
 | (2,2)=> -q/120-s/120-t/120
 | _=>0

def numCoeff(a c d:ℝ):Label→ℝ:=
 channelRead (diagCoeff c d) (mixCoeff a c d) (mixCoeff a d c)
  (diagCoeff a d) (mixCoeff c d a) (diagCoeff a c)

theorem num_expansion(a c d:ℝ):
 (fun x y=>treeNum a c d 1 (rs x y) (rt x y))=
 finiteExpansion stressLabels (numCoeff a c d):=by
 funext x y
 norm_num [treeNum,finiteExpansion,stressLabels,numCoeff,channelRead,
  realHarm00,realHarm10,realHarm11,realHarm20,realHarm21,realHarm22]
 ring

def treeBody(A a c d:ℝ):ℝ→ℝ→ℝ:=fun x y=>
 SourceBridge.fullSource A 0 a a c d (rs x y) (rt x y)
theorem actual_tree_expansion {A:ℝ}(hA:0<A)(a c d:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 treeBody A a c d=
 finiteExpansion stressLabels (fun i=>(SourceBridge.scale A 2/den a c d)*numCoeff a c d i):=by
 funext x y
 unfold treeBody
 rw [physical_tree_num hA a c d _ _ hD ha hc hd]
 have E:=congrFun (congrFun (num_expansion a c d) x) y
 rw [E]
 unfold finiteExpansion
 rw [show SourceBridge.scale A 2*((∑ i∈stressLabels,numCoeff a c d i*realHarm i.1 i.2 x y)/den a c d)=
  (SourceBridge.scale A 2/den a c d)*(∑ i∈stressLabels,numCoeff a c d i*realHarm i.1 i.2 x y) by ring,
  Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 ring

theorem actual_tree_projected {A:ℝ}(hA:0<A)(a c d:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1)(n m:ℕ)(hm:m≤n):
 projection n m (treeBody A a c d)=
 if (n,m)∈stressLabels then (SourceBridge.scale A 2/den a c d)*numCoeff a c d (n,m) else 0:=by
 rw [actual_tree_expansion hA a c d hD ha hc hd,
  actual_projection _ _ hm _ _ stress_labels_valid]

def numVec(a c d:ℝ):I6→ℝ:=fun i=>numCoeff a c d (lab i)

theorem numVec_swap13(a c d:ℝ):M13 *ᵥ numVec d c a=numVec a c d:=by
 funext i
 fin_cases i <;>norm_num [M13,numVec,lab,numCoeff,channelRead,mulVec,dotProduct,Fin.sum_univ_succ,diagCoeff,mixCoeff] <;>ring
theorem numVec_swap12(a c d:ℝ):M12 *ᵥ numVec a d c=numVec a c d:=by
 funext i
 fin_cases i <;>norm_num [M12,numVec,lab,numCoeff,channelRead,mulVec,dotProduct,Fin.sum_univ_succ,diagCoeff,mixCoeff] <;>ring

def actualProjectedVector(A a c d:ℝ):I6→ℝ:=
 fun i=>projection (lab i).1 (lab i).2 (treeBody A a c d)

lemma physical_vector {A:ℝ}(hA:0<A)(a c d:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 actualProjectedVector A a c d=(SourceBridge.scale A 2/den a c d) • numVec a c d:=by
 funext i
 unfold actualProjectedVector numVec
 rw [actual_tree_projected hA a c d hD ha hc hd _ _ (by fin_cases i <;> decide)]
 fin_cases i <;>norm_num [stressLabels,lab,Pi.smul_apply,smul_eq_mul]

theorem actual_projected_exchange13 {A:ℝ}(hA:0<A)(a c d:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 M13 *ᵥ actualProjectedVector A d c a=actualProjectedVector A a c d:=by
 rw [physical_vector hA d c a (by linarith) hd hc ha,
     physical_vector hA a c d hD ha hc hd,Matrix.mulVec_smul,numVec_swap13,
     den_swap13 a c d]
theorem actual_projected_exchange12 {A:ℝ}(hA:0<A)(a c d:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 M12 *ᵥ actualProjectedVector A a d c=actualProjectedVector A a c d:=by
 rw [physical_vector hA a d c (by linarith) ha hd hc,
     physical_vector hA a c d hD ha hc hd,Matrix.mulVec_smul,numVec_swap12,
     den_swap12 a c d]

theorem measure_projected_exchange13 {A:ℝ}(hA:0<A)(a c d:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 M13 *ᵥ (mellinMeasure d c a • actualProjectedVector A d c a)=
 mellinMeasure a c d • actualProjectedVector A a c d:=by
 rw [Matrix.mulVec_smul,actual_projected_exchange13 hA a c d hD ha hc hd,measure_swap13 a c d]

#print axioms actual_tree_projected
#print axioms actual_projected_exchange13
#print axioms actual_projected_exchange12
#print axioms measure_projected_exchange13
end AdS5CFT4.SUSY.RChannel
