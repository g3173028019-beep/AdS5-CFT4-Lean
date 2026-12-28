import AdS5CFT4.Localization.SurfaceProbe
/-! # Actual spherical surface-defect Euler log for the zero-residue D3 probe
At u=0 SurfaceProbe gives H³×S¹ with equal radii; the conventional
vanishing pullback of the AdS-space C₄ on the internal-turning branch
is the specified classical probe input. Compute the H³ spherical
volume/counterterm itself and its log coefficient; the anomaly
normalization F_def=−b log(R/ε)/3 is the input of 1812.08745 Eq.10.
Separately count the true finite rectangular hyper/vector color
slots of the (4,4) Levi flag GLSM; its anomaly-identification input
is c=6(dim_H−dim_V), not a derivation of its interacting IR theory. -/
open Real Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceSphereAnomaly
def hyperPoint (r t p:ℝ):Fin 4→ℝ:=
  ![cosh r,sinh r*sin t*cos p,sinh r*sin t*sin p,sinh r*cos t]
def eta (u v:Fin 4→ℝ):ℝ:= -(u 0*v 0)+u 1*v 1+u 2*v 2+u 3*v 3
def radial(r t p:ℝ):Fin 4→ℝ:=
  ![sinh r,cosh r*sin t*cos p,cosh r*sin t*sin p,cosh r*cos t]
def polar(r t p:ℝ):Fin 4→ℝ:=
  ![0,sinh r*cos t*cos p,sinh r*cos t*sin p,-sinh r*sin t]
def azimuth(r t p:ℝ):Fin 4→ℝ:=
  ![0,-sinh r*sin t*sin p,sinh r*sin t*cos p,0]
theorem actual_tangents(r t p:ℝ)(i:Fin 4):
    HasDerivAt (fun x ↦hyperPoint x t p i) (radial r t p i) r ∧
    HasDerivAt (fun x ↦hyperPoint r x p i) (polar r t p i) t ∧
    HasDerivAt (fun x ↦hyperPoint r t x i) (azimuth r t p i) p:=by
  fin_cases i <;> simp only [hyperPoint,radial,polar,azimuth,Matrix.cons_val]
  · exact ⟨hasDerivAt_cosh _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  · constructor
    · exact ((hasDerivAt_sinh r).mul_const (sin t)).mul_const (cos p)
    · constructor
      · exact (((hasDerivAt_sin t).const_mul (sinh r)).mul_const (cos p))
      · change HasDerivAt (fun x:ℝ ↦sinh r*sin t*cos x) (-sinh r*sin t*sin p) p
        convert (hasDerivAt_cos p).const_mul (sinh r*sin t) using 1 <;>ring
  · constructor
    · exact ((hasDerivAt_sinh r).mul_const (sin t)).mul_const (sin p)
    · constructor
      · exact (((hasDerivAt_sin t).const_mul (sinh r)).mul_const (sin p))
      · exact (hasDerivAt_sin p).const_mul _
  · refine ⟨(hasDerivAt_sinh r).mul_const _,?_,hasDerivAt_const _ _⟩
    change HasDerivAt (fun x:ℝ ↦sinh r*cos x) (-sinh r*sin t) t
    convert (hasDerivAt_cos t).const_mul (sinh r) using 1 <;>ring
theorem metric (r t p:ℝ):
    eta (hyperPoint r t p) (hyperPoint r t p)= -1 ∧
    eta (radial r t p) (radial r t p)=1 ∧
    eta (polar r t p) (polar r t p)=sinh r^2 ∧
    eta (azimuth r t p) (azimuth r t p)=sinh r^2*sin t^2 ∧
    eta (radial r t p) (polar r t p)=0 ∧
    eta (radial r t p) (azimuth r t p)=0 ∧
    eta (polar r t p) (azimuth r t p)=0:=by
  simp only [eta,hyperPoint,radial,polar,azimuth,Matrix.cons_val]
  have A:=sin_sq_add_cos_sq t
  have B:=sin_sq_add_cos_sq p
  have C:=cosh_sq_sub_sinh_sq r
  constructor
  · linear_combination (sinh r)^2*(sin t)^2*B+(sinh r)^2*A-C
  constructor
  · linear_combination (cosh r)^2*(sin t)^2*B+(cosh r)^2*A+C
  constructor
  · linear_combination (sinh r)^2*(cos t)^2*B+(sinh r)^2*A
  constructor
  · linear_combination (sinh r)^2*(sin t)^2*B
  constructor
  · linear_combination (cosh r)*(sinh r)*(sin t)*(cos t)*B
  constructor <;> ring
def volume (L r:ℝ):ℝ:=4*π*L^3*(∫t in (0:ℝ)..r,sinh t^2)
def counter (L r:ℝ):ℝ:=L/2*(4*π*L^2*sinh r^2)
def ren (T L r:ℝ):ℝ:=T*(volume L r-counter L r)
theorem actual_volume (L r:ℝ):volume L r=π*L^3*(sinh (2*r)-2*r):=by
  have D(t:ℝ):HasDerivAt (fun x:ℝ ↦sinh (2*x)/4-x/2) (sinh t^2) t:=by
    convert (((hasDerivAt_id t).const_mul 2).sinh.div_const 4).sub ((hasDerivAt_id t).div_const 2) using 1
    · funext x;rfl
    · simp only [id_eq,mul_one];rw [cosh_two_mul];nlinarith [cosh_sq_sub_sinh_sq t]
  have I:Continuous (fun t:ℝ ↦sinh t^2):=by fun_prop
  unfold volume
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦D t) (I.intervalIntegrable _ _)]
  simp;ring
theorem ren_exact (T L r:ℝ):ren T L r=π*T*L^3*(1-2*r-exp (-2*r)):=by
  rw [ren,actual_volume];unfold counter
  have C:cosh (2*r)=1+2*sinh r^2:=by rw [cosh_two_mul];nlinarith [cosh_sq_sub_sinh_sq r]
  have A:sinh (2*r)-cosh (2*r)= -exp (-2*r):=by rw [sinh_eq,cosh_eq];ring
  nlinarith only [congrArg (fun x:ℝ ↦π*T*L^3*x) C,congrArg (fun x:ℝ ↦π*T*L^3*x) A]
theorem cutoff (T L:ℝ){t:ℝ}(H:0<t):
    ren T L (-log t)+2*π*T*L^3*log (1/t)=π*T*L^3*(1-t^2):=by
  rw [ren_exact,log_div (by norm_num) H.ne',log_one,zero_sub,show -2*(-log t)=2*log t by ring,
     show 2*log t=log t+log t by ring,exp_add,exp_log H]
  ring
theorem finite_part (T L:ℝ):
    Tendsto (fun t:ℝ ↦ren T L (-log t)+2*π*T*L^3*log (1/t)) (𝓝[>] 0) (𝓝 (π*T*L^3)):=by
  have A:Continuous (fun t:ℝ ↦π*T*L^3*(1-t^2)):=by fun_prop
  have K:Tendsto (fun t:ℝ ↦π*T*L^3*(1-t^2)) (𝓝[>] 0) (𝓝 (π*T*L^3)):=by
    simpa using (A.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  apply K.congr';filter_upwards [self_mem_nhdsWithin] with t H
  exact (cutoff T L H).symm
def bProbe(T L:ℝ):ℝ:=6*π*T*L^3
theorem D3b(N:ℕ){L T3:ℝ}(F:T3*L^4=(N:ℝ)/(2*π^2)):
    bProbe (2*π*L*T3) L=6*(N:ℝ):=by
  unfold bProbe
  calc _=12*π^2*(T3*L^4):=by ring
       _=_:=by rw [F];field_simp [pi_ne_zero] <;> ring
def prefixN {m:ℕ}(n:Fin m→ℕ)(i:Fin m):ℕ:=∑j∈univ.filter (fun j ↦j < i),n j
abbrev HSlot {m:ℕ}(n:Fin m→ℕ):=Σi:Fin m,Fin (prefixN n i)×Fin (prefixN n i+n i)
abbrev VSlot {m:ℕ}(n:Fin m→ℕ):=Σi:Fin m,Fin (prefixN n i)×Fin (prefixN n i)
def bCount {m:ℕ}(n:Fin m→ℕ):ℝ:=6*((Fintype.card (HSlot n):ℝ)-(Fintype.card (VSlot n):ℝ))
theorem square_sum {m:ℕ}(x:Fin m→ℝ):
    (∑i,x i)^2=(∑i,(x i)^2)+2*(∑i,x i*(∑j∈univ.filter (fun j ↦j < i),x j)):=by
  have E(i j:Fin m):x i*x j=(if j < i then x i*x j else 0)+(if j = i then x i*x j else 0)+(if i < j then x i*x j else 0):=by
    rcases lt_trichotomy j i with H|H|H <;> simp [H,ne_of_lt,ne_of_gt,not_lt_of_ge,le_of_lt]
  have A:(∑i:Fin m,∑j:Fin m,if i < j then x i*x j else 0)=(∑i:Fin m,∑j:Fin m,if j < i then x i*x j else 0):=by
    rw [Finset.sum_comm];apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    split_ifs <;> ring
  have B:(∑i:Fin m,∑j:Fin m,if j < i then x i*x j else 0)=∑i,x i*(∑j∈univ.filter (fun j ↦j < i),x j):=by
    apply sum_congr rfl;intro i _
    rw [←sum_filter,mul_sum]
  have C:(∑i:Fin m,∑j:Fin m,if j = i then x i*x j else 0)=(∑i:Fin m,(x i)^2):=by
    apply sum_congr rfl;intro i _
    simp [sq]
  have F:(∑i:Fin m,∑j:Fin m,x i*x j)=∑i:Fin m,∑j:Fin m,((if j < i then x i*x j else 0)+(if j = i then x i*x j else 0)+(if i < j then x i*x j else 0)):=by
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;exact E i j
  calc _=(∑i:Fin m,∑j:Fin m,x i*x j):=by rw [sq,sum_mul];simp_rw [mul_sum]
       _=_:=by rw [F];simp_rw [sum_add_distrib];rw [A,B,C];ring
theorem b_expected {m:ℕ}(n:Fin m→ℕ):
    bCount n=3*((∑i:Fin m,(n i:ℝ))^2-∑i:Fin m,(n i:ℝ)^2):=by
  unfold bCount
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Nat.cast_sum,Nat.cast_mul,Nat.cast_add]
  rw [square_sum];unfold prefixN;simp only [Nat.cast_sum]
  rw [←sum_sub_distrib];simp_rw [mul_add,add_sub_cancel_left,mul_comm]
  ring
#print axioms actual_tangents
#print axioms metric
#print axioms finite_part
#print axioms D3b
#print axioms b_expected
end AdS5CFT4.Localization.SurfaceSphereAnomaly
