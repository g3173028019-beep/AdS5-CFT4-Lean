import AdS5CFT4.Perturbative.QuarterBPSPhysical
import AdS5CFT4.Protected.QuarterBPSLiteralCenter
/-! Real color derivative contraction in the X flavor of the
actual quarter-BPS and Konishi-descendant polynomial sector.
The other flavor remains a genuine matrix coordinate, not a
fitted invariant. Traces with singleton factors are retained
until their exact SU center subtraction. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.Quarter
abbrev P(N:ℕ):=Pol (Fin N) ℂ
def lapX{N:ℕ}(F:P N):P N:=∑i:Fin N,∑j:Fin N,part false i j (part false j i F)
def lapCross{N:ℕ}(F G:P N):P N:=∑i:Fin N,∑j:Fin N,part false i j F*part false j i G

theorem lap_obs{N:ℕ}(w:Word):lapX (obs w:P N)=(orderedCuts false false w:Mat (Fin N) (P N)).trace:=by
 unfold lapX Matrix.trace
 apply sum_congr rfl;intro i _
 exact orderedCuts_entries false false w i i

lemma lap_add{N:ℕ}(F G:P N):lapX (F+G)=lapX F+lapX G:=by unfold lapX part;simp [sum_add_distrib]
lemma lap_scale{N:ℕ}(c:ℂ)(F:P N):lapX (C c*F)=C c*lapX F:=by
 unfold lapX part
 simp only [pderiv_C_mul,←mul_sum]
lemma lap_mul{N:ℕ}(F G:P N):lapX (F*G)=lapX F*G+F*lapX G+2*lapCross F G:=by
 unfold lapX lapCross part
 simp only [pderiv_mul,map_add,sum_add_distrib]
 have E:(∑i:Fin N,∑j:Fin N,pderiv (false,i,j) F*pderiv (false,j,i) G)=
    ∑i:Fin N,∑j:Fin N,pderiv (false,j,i) F*pderiv (false,i,j) G:=by rw [sum_comm]
 simp only [←sum_mul,←mul_sum]
 rw [E]
 ring

lemma lap_emptyX{N:ℕ}(w:Word)(h:false∉w):lapX (obs w:P N)=0:=by
 have H:cuts false w=[]:=by
   induction w with
   | nil=>rfl
   | cons x xs ih=>
     have E:x≠false:=by intro H;apply h;simp [H]
     have G:false∉xs:=by intro H;apply h;simp [H]
     simp [cuts,E,ih G]
 rw [lap_obs]
 simp [orderedCuts,H]

lemma lap_XX(N:ℕ):lapX (obs [false,false]:P N)=C (2*(N:ℂ)^2):=by
 rw [lap_obs]
 simp [orderedCuts,cuts,word,obs,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,map_ofNat]
 ring

lemma lap_XXYY(N:ℕ):lapX (blockFour:P N)=C (2*(N:ℂ))*obs [true,true]:=by
 rw [blockFour,lap_obs]
 simp [orderedCuts,cuts,word,obs,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,map_ofNat]
 ring

lemma lap_XYXY(N:ℕ):lapX (alternatingFour:P N)=2*(obs [true]:P N)^2:=by
 rw [alternatingFour,lap_obs]
 simp [orderedCuts,cuts,word,obs,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,map_ofNat]
 ring

def Dpoly(N:ℕ):P N:=blockFour-alternatingFour
def Ytwo(N:ℕ):P N:=obs [true,true]-C ((N:ℂ)⁻¹)*(obs [true])^2

theorem actual_D_lap(N:ℕ)(hN:N≠0):lapX (Dpoly N)=C (2*(N:ℂ))*Ytwo N:=by
 unfold Dpoly Ytwo
 have E:lapX ((blockFour:P N)-alternatingFour)=lapX (blockFour:P N)-lapX (alternatingFour:P N):=by
   unfold lapX part;simp [sum_sub_distrib]
 rw [E,lap_XXYY,lap_XYXY,mul_sub,←mul_assoc,←map_mul]
 have Z:(N:ℂ)≠0:=by exact_mod_cast hN
 rw [show (2*(N:ℂ))*(N:ℂ)⁻¹=2 by field_simp [Z],map_ofNat]

#print axioms lap_obs
#print axioms lap_XXYY
#print axioms actual_D_lap
end AdS5CFT4.Protected.QuarterMixed
