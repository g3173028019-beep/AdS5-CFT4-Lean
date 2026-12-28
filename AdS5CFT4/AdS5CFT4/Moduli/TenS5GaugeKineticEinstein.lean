import AdS5CFT4.Gauge.KKNonlinearTFibreTrace
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.GaugeKineticEinstein
open Matrix Real Finset AdS5CFT4.Gauge.KKNonAbelian
open scoped Matrix BigOperators
section PureCurvature
/-- Selected homogeneous gauge curvature bracket, two spacelike
horizontal and one aligned unit vertical direction. Frozen other
metric jets do not contribute to this pure F² coefficient. -/
def br(c:ℝ)(i j k:Fin 3):ℝ:=
  if i=0∧j=1∧k=2 then c else if i=1∧j=0∧k=2 then -c else 0
def gam(c:ℝ)(i j k:Fin 3):ℝ:=(br c i j k-br c j k i+br c k i j)/2
def riem(c:ℝ)(i j k l:Fin 3):ℝ:=
  ∑m,(gam c j k m*gam c i m l-gam c i k m*gam c j m l-br c i j m*gam c m k l)
def ric(c:ℝ)(i:Fin 3):ℝ:=∑j,riem c j i i j
theorem actual_horizontal_curvature(c:ℝ):ric c 0= -c^2/2:=by
  norm_num [ric,riem,gam,br,Fin.sum_univ_succ] <;>ring
end PureCurvature

section Tango
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
def gaugeTensor(T F:PMat ι):PMat ι:=T⁻¹*F*T⁻¹
def gaugeSq(T F:PMat ι):ℝ:=(F*T⁻¹*(F*T⁻¹)).trace
def normFY(T F:PMat ι)(y:ι→ℝ):ℝ:=(F*ᵥy)⬝ᵥ(T⁻¹*ᵥ(F*ᵥy))
def normalGauge(T F:PMat ι)(y:ι→ℝ):ℝ:=normFY T F y/qWarp T y
lemma gaugeTensor_skew(T F:PMat ι)(hs:Tᵀ=T)(hf:Fᵀ= -F):
  (gaugeTensor T F)ᵀ= -gaugeTensor T F:=by
  unfold gaugeTensor
  simp only [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,hs,hf,Matrix.mul_neg,neg_mul,Matrix.mul_assoc]
lemma skew_zero(F:PMat ι)(hf:Fᵀ= -F)(y:ι→ℝ):qWarp F y=0:=by
  have H:=Matrix.dotProduct_transpose_mulVec F y y
  rw [hf,Matrix.neg_mulVec,dotProduct_neg] at H
  unfold qWarp
  linarith
lemma skew_norm(T F:PMat ι)(hf:Fᵀ= -F)(y:ι→ℝ):
 qWarp (F*T⁻¹*F) y = -normFY T F y:=by
  unfold qWarp normFY
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  have H:=Matrix.dotProduct_transpose_mulVec F y (T⁻¹*ᵥ(F*ᵥy))
  rw [hf,Matrix.neg_mulVec,dotProduct_neg,dotProduct_comm (T⁻¹*ᵥ(F*ᵥy)) (F*ᵥy)] at H
  linarith
/-- Exact Q rank correction to the two-form metric projection, using
the actual tangent rank-one projector already kernel checked. -/
theorem actual_Q_gauge_square(T F:PMat ι)(hs:Tᵀ=T)(hf:Fᵀ= -F)(hn:T.det≠0)(y:ι→ℝ)(D:qWarp T y≠0):
  ((tangentQ T y*gaugeTensor T F)*(tangentQ T y*gaugeTensor T F)).trace=
     gaugeSq T F+2*normalGauge T F y:=by
  have E:tangentQ T y*gaugeTensor T F=projectedScalar T F y:=by
    unfold gaugeTensor projectedScalar
    calc _=(tangentQ T y*T⁻¹)*(F*T⁻¹):=by simp only [Matrix.mul_assoc]
         _=_:=by rw [actual_tangentQ_times_inverse T hs hn y]
  rw [E,actual_projected_scalar_square T F hn y,skew_norm T F hf y]
  unfold relativeWarp gaugeSq normalGauge
  rw [skew_zero F hf y,zero_div]
  ring

def projected(T F:PMat ι)(E:Matrix ι κ ℝ):PMat κ:=Eᵀ*gaugeTensor T F*E
def normTwo(M:PMat κ):ℝ:=(1/2)*∑i:κ,∑j:κ,(M i j)^2
lemma projected_skew(T F:PMat ι)(hs:Tᵀ=T)(hf:Fᵀ= -F)(E:Matrix ι κ ℝ):
    (projected T F E)ᵀ= -projected T F E:=by
  unfold projected
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,gaugeTensor_skew T F hs hf,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
lemma normTwo_trace(M:PMat κ)(h:Mᵀ= -M):normTwo M= -(1/2)*(M*M).trace:=by
  have E(i j:κ):M j i= -M i j:=by
    have H:=congrFun (congrFun h i) j
    simpa using H
  have E':(M*M).trace= -(∑i:κ,∑j:κ,(M i j)^2):=by
    change (∑i:κ,∑j:κ,M i j*M j i)=_
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [E i j];ring
  rw [E'];unfold normTwo;ring
theorem actual_tangent_two_norm(T F:PMat ι)(hs:Tᵀ=T)(hf:Fᵀ= -F)(hn:T.det≠0)(y:ι→ℝ)(D:qWarp T y≠0)
 (E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y):
 normTwo (projected T F E)= -gaugeSq T F/2-normalGauge T F y:=by
  rw [normTwo_trace _ (projected_skew T F hs hf E)]
  let K:=gaugeTensor T F
  let Q:=tangentQ T y
  have H:(projected T F E*projected T F E).trace=(Q*K*(Q*K)).trace:=by
    unfold projected
    change ((Eᵀ*K*E)*(Eᵀ*K*E)).trace=_
    calc _=(Eᵀ*(K*(E*Eᵀ)*K)*E).trace:=by simp only [Matrix.mul_assoc]
         _=(Q*K*(Q*K)).trace:=by
           rw [Matrix.trace_mul_comm (Eᵀ*(K*(E*Eᵀ)*K)) E,←Matrix.mul_assoc E Eᵀ _,frame]
           simp only [Matrix.mul_assoc,Q]
  rw [H]
  change -(1/2)*((tangentQ T y*gaugeTensor T F)*(tangentQ T y*gaugeTensor T F)).trace=_
  rw [actual_Q_gauge_square T F hs hf hn y D];ring
end Tango

namespace RRWeight
abbrev Ix:=Fin 10
def electric(i j:Fin 5):Finset Ix:=insert ⟨5+i.val,by omega⟩ (insert ⟨5+j.val,by omega⟩ {0,3,4})
def magnetic(i j:Fin 5):Finset Ix:=univ\electric i j
def diagWeight(S:Finset Ix)(i:Ix):ℤ:=if i∈S then if (0:Ix)∈S.erase i then -1 else 1 else 0
/-- Actual electric and magnetic support signs for the selected F12
term in the EOM. Physical source sum uses distinct i,j only. -/
lemma actual_electric_sign(i j:Fin 5):diagWeight (electric i j) 1-diagWeight (electric i j) 3=1:=by
 fin_cases i <;> fin_cases j <;> decide
lemma actual_magnetic_sign(i j:Fin 5):diagWeight (magnetic i j) 1-diagWeight (magnetic i j) 3=1:=by
 fin_cases i <;> fin_cases j <;> decide
lemma actual_background_sign:
 diagWeight ({0,1,2,3,4}:Finset Ix) 1-diagWeight {0,1,2,3,4} 3=0 ∧
 diagWeight ({5,6,7,8,9}:Finset Ix) 1-diagWeight {5,6,7,8,9} 3=0:=by decide
end RRWeight

/-- Selected pure F² jet at connection zero, DT=0, symmetric gauge
derivative jet=0, fixing other metric jets. The bracket magnitude c
arises from physical −F·Y (dimensionless connection), external
orthonormal conversion 1/a, internal length L/√a. Mixed electric
F5 coefficient scale L/√a; original sparse oriented RR stress and
pure gauge-curvature bracket isolation are physical inputs. -/
theorem physical_gauge_kinetic_row {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
 (T F:PMat ι)(hs:Tᵀ=T)(hf:Fᵀ= -F)(hn:T.det≠0)(y:ι→ℝ)(D:0<qWarp T y)
 (E:Matrix ι κ ℝ)(frame:E*Eᵀ=tangentQ T y)
 {a L c b rrdiff:ℝ}(ap:0<a)(lp:0<L)(ha:a^2=qWarp T y)
 (cSq:c^2=L^2/a^3*normFY T F y)
 (stress:rrdiff=(1/2)*(L/sqrt a)^2*normTwo (projected T F E))
 (ein:b+a*ric c 0=a*rrdiff):
 b= -L^2*gaugeSq T F/4:=by
  rw [actual_horizontal_curvature,cSq,stress,actual_tangent_two_norm T F hs hf hn y D.ne' E frame] at ein
  unfold normalGauge at ein
  rw [←ha] at ein
  have H:(L/sqrt a)^2=L^2/a:=by rw [div_pow,sq_sqrt ap.le]
  rw [H] at ein
  have J:a*(-(L^2/a^3*normFY T F y)/2)= -L^2/2*(normFY T F y/a^2):=by field_simp [ap.ne'] <;>ring
  rw [J] at ein
  have K:a*(1/2*(L^2/a)*(-gaugeSq T F/2-normFY T F y/a^2))=
    L^2/2*(-gaugeSq T F/2-normFY T F y/a^2):=by field_simp [ap.ne'] <;>ring
  rw [K] at ein
  linear_combination ein
#print axioms actual_horizontal_curvature
#print axioms actual_Q_gauge_square
#print axioms actual_tangent_two_norm
#print axioms RRWeight.actual_electric_sign
#print axioms RRWeight.actual_magnetic_sign
#print axioms physical_gauge_kinetic_row
end AdS5CFT4.Moduli.GaugeKineticEinstein
