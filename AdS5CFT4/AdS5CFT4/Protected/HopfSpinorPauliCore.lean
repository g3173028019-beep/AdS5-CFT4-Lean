import AdS5CFT4.Moduli.CircleKKKoszul
import AdS5CFT4.SUSY.SchurIIBTenGamma
/-! Genuine spin-connection lift of the actual constant-radius
circle Koszul connection. Abstract base index type allows both
the actual nine-dimensional Hopf horizontal base and the
external-only curvature contribution. The vertical Clifford
matrix anticommutes with every horizontal one. The resulting
metric Dirac Pauli term contains the ordered sum with coefficient
+1/8, not an assumed gyromagnetic factor. -/
noncomputable section
set_option maxHeartbeats 300000
namespace AdS5CFT4.Protected.Dilatino.Hopf
open Matrix Finset AdS5CFT4.Moduli.CircleKK
open AdS5CFT4.SUSY.IIBSpin
open scoped Classical BigOperators
variable {ι:Type*}[Fintype ι]
variable {R:Type*}[Ring R][Algebra ℂ R]

def vertical:Lift ι:=.inr ()

def spinConnection(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→R)(k:Lift ι):R:=
 (1/4:ℂ) • ∑i:Lift ι,∑j:Lift ι,
   ((sg η i*koszulRaised η F k j i:ℝ):ℂ) • (G i*G j)

def metricDirac(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→R):R:=
 ∑k:Lift ι,G k*spinConnection η F G k

def pauli(F:ι→ι→ℝ)(G:Lift ι→R):R:=
 ∑a:ι,∑b:ι,(F a b:ℂ) • (G (.inl a)*G (.inl b)*G vertical)

lemma etaCancel(η:ι→ℝ)(F:ι→ι→ℝ)(hη:∀a,(η a)^2=1)(a b:ι):
 η b*(η b*F a b/2)=F a b/2:=by
 rw [show η b*(η b*F a b/2)=(η b)^2*(F a b/2) by ring,hη,one_mul]

theorem horizontal_spin(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→R)
 (hη:∀a,(η a)^2=1)(hF:∀a b,F a b= -F b a)
 (hG:∀a:ι,G vertical*G (.inl a)= -(G (.inl a)*G vertical))(a:ι):
 spinConnection η F G (.inl a)=
 (1/4:ℂ) • ∑b:ι,(F a b:ℂ) • (G (.inl b)*G vertical):=by
 unfold spinConnection
 simp_rw [true_koszul η F hη hF]
 simp only [Fintype.sum_sum_type,Fintype.sum_unique,sg,Sum.elim_inl,Sum.elim_inr,gamma,zero_mul,mul_zero,one_mul,
   Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,zero_add,add_zero,etaCancel η F hη]
 change (1/4:ℂ) • ((∑b:ι,((F a b/2:ℝ):ℂ) • (G (.inl b)*G vertical))+
    ∑b:ι,((-F a b/2:ℝ):ℂ) • (G vertical*G (.inl b)))=_
 rw [←Finset.sum_add_distrib]
 congr 1
 apply Finset.sum_congr rfl
 intro b _
 rw [hG]
 push_cast
 module

theorem vertical_spin(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→R)
 (hη:∀a,(η a)^2=1)(hF:∀a b,F a b= -F b a):
 spinConnection η F G vertical=
 (-1/8:ℂ) • ∑a:ι,∑b:ι,(F a b:ℂ) • (G (.inl a)*G (.inl b)):=by
 unfold spinConnection vertical
 simp_rw [true_koszul η F hη hF]
 simp only [Fintype.sum_sum_type,Fintype.sum_unique,sg,Sum.elim_inl,Sum.elim_inr,gamma,zero_mul,mul_zero,one_mul,
   Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,zero_add,add_zero,etaCancel η F hη]
 change (1/4:ℂ) • (∑a:ι,∑b:ι,((F b a/2:ℝ):ℂ) • (G (.inl a)*G (.inl b)))=_
 calc _=(1/4:ℂ) • ∑a:ι,∑b:ι,(-1/2:ℂ) • ((F a b:ℂ) • (G (.inl a)*G (.inl b))) :=by
       congr 1
       apply sum_congr rfl
       intro a _
       apply sum_congr rfl
       intro b _
       rw [hF b a]
       push_cast
       module
      _=_:=by
        simp_rw [←Finset.smul_sum]
        rw [smul_smul]
        norm_num

lemma vertical_even_comm(G:Lift ι→R)
 (hG:∀a:ι,G vertical*G (.inl a)= -(G (.inl a)*G vertical))(a b:ι):
 G vertical*(G (.inl a)*G (.inl b))=G (.inl a)*G (.inl b)*G vertical:=by
 rw [←mul_assoc,hG,neg_mul,mul_assoc,hG,mul_neg,neg_neg,←mul_assoc]

theorem horizontal_dirac(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→R)
 (hη:∀a,(η a)^2=1)(hF:∀a b,F a b= -F b a)
 (hG:∀a:ι,G vertical*G (.inl a)= -(G (.inl a)*G vertical)):
 (∑a:ι,G (.inl a)*spinConnection η F G (.inl a))=(1/4:ℂ) • pauli F G:=by
 calc
  _ = ∑a:ι,(1/4:ℂ) • ∑b:ι,(F a b:ℂ) • (G (.inl a)*G (.inl b)*G vertical) :=by
   apply sum_congr rfl
   intro a _
   rw [horizontal_spin η F G hη hF hG,mul_smul_comm,mul_sum]
   congr 1
   apply sum_congr rfl
   intro b _
   rw [mul_smul_comm,←mul_assoc]
  _ = _ :=by unfold pauli;rw [←Finset.smul_sum]

theorem vertical_dirac(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→R)
 (hη:∀a,(η a)^2=1)(hF:∀a b,F a b= -F b a)
 (hG:∀a:ι,G vertical*G (.inl a)= -(G (.inl a)*G vertical)):
 G vertical*spinConnection η F G vertical=(-1/8:ℂ) • pauli F G:=by
 rw [vertical_spin η F G hη hF,mul_smul_comm]
 unfold pauli
 congr 1
 simp_rw [mul_sum,mul_smul_comm,vertical_even_comm G hG]

/-- The literal net Pauli term of the original spin connection.
Actual horizontal and vertical connection pieces carry relative
coefficients +1/4 and −1/8, leaving +1/8. -/
theorem actual_metric_pauli(η:ι→ℝ)(F:ι→ι→ℝ)(G:Lift ι→R)
 (hη:∀a,(η a)^2=1)(hF:∀a b,F a b= -F b a)
 (hG:∀a:ι,G vertical*G (.inl a)= -(G (.inl a)*G vertical)):
 metricDirac η F G=(1/8:ℂ) • pauli F G:=by
 unfold metricDirac
 simp only [Fintype.sum_sum_type,Fintype.sum_unique]
 change (∑a:ι,G (.inl a)*spinConnection η F G (.inl a))+ G vertical*spinConnection η F G vertical=_
 rw [horizontal_dirac η F G hη hF hG,vertical_dirac η F G hη hF hG,←add_smul]
 norm_num

#print axioms actual_metric_pauli
end AdS5CFT4.Protected.Dilatino.Hopf
