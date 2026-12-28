import AdS5CFT4.Perturbative.ThermalHardColor
import AdS5CFT4.Perturbative.ThermalHardThreeVertex

/-! The quartic reduced Yang–Mills vacuum graph comes from
(g²/4) f^{abc} f^{ade} A_μ^b A_ν^c A_μ^d A_ν^e.
There are three Wick pairings of these four ordered legs.
Polarization and color delta factors are independent, so
the full Wick contraction separates into the product of
their genuine finite sums for each pairing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalHard
open Matrix Finset
open AdS5CFT4.Perturbative.QuarticAdjoint
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def deltaC(a b:ι):ℂ:=if a=b then 1 else 0
def wickColorA(B:TraceBasis N ι):ℂ:=∑b:ι,∑c:ι,∑a:ι,∑d:ι,∑e:ι,
  structConst B a b c*structConst B a d e*deltaC b c*deltaC d e
def wickColorB(B:TraceBasis N ι):ℂ:=∑b:ι,∑c:ι,∑a:ι,∑d:ι,∑e:ι,
  structConst B a b c*structConst B a d e*deltaC b d*deltaC c e
def wickColorC(B:TraceBasis N ι):ℂ:=∑b:ι,∑c:ι,∑a:ι,∑d:ι,∑e:ι,
  structConst B a b c*structConst B a d e*deltaC b e*deltaC c d

theorem wick_color_measured(h:0<N)(B:TraceBasis N ι):
    wickColorA B=0 ∧ wickColorB B=(N:ℂ)*((N:ℂ)^2-1) ∧
      wickColorC B= -((N:ℂ)*((N:ℂ)^2-1)):=by
  refine ⟨?_,?_,?_⟩
  · unfold wickColorA
    have E(a b c d e:ι):
        structConst B a b c*structConst B a d e*deltaC b c*deltaC d e=0:=by
      by_cases H:b=c
      · subst c;simp [diagonal_bc]
      · simp [deltaC,H]
    simp_rw [E];simp
  · unfold wickColorB
    have E(a b c d e:ι):structConst B a b c*structConst B a d e*deltaC b d*deltaC c e=
        if b=d then if c=e then (structConst B a b c)^2 else 0 else 0:=by
      by_cases H:b=d <;>by_cases J:c=e <;>simp [deltaC,H,J,pow_two]
    simp_rw [E]
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    exact measured_color_factor h B
  · unfold wickColorC
    have E(a b c d e:ι):structConst B a b c*structConst B a d e*deltaC b e*deltaC c d=
        if c=d then if b=e then -(structConst B a b c)^2 else 0 else 0:=by
      by_cases H:c=d <;>by_cases J:b=e
      · subst d;subst e
        rw [anti_bc B a b c]
        simp [deltaC,pow_two]
      · simp [deltaC,H,J]
      · simp [deltaC,H,J]
      · simp [deltaC,H,J]
    simp_rw [E]
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,Finset.sum_neg_distrib]
    rw [measured_color_factor h B]

def wickLorA(D:ℕ):ℂ:=∑i:Fin D,∑j:Fin D,metric i j*metric i j
def wickLorB(D:ℕ):ℂ:=∑i:Fin D,∑j:Fin D,metric i i*metric j j
def wickLorC(D:ℕ):ℂ:=∑i:Fin D,∑j:Fin D,metric i j*metric j i

theorem wick_lorentz_measured(D:ℕ):
    wickLorA D=(D:ℂ) ∧ wickLorB D=(D:ℂ)^2 ∧ wickLorC D=(D:ℂ):=by
  have E(i j:Fin D):metric i j*metric i j=metric i j:=by by_cases H:i=j <;>simp [metric,H]
  have F(i j:Fin D):metric i j*metric j i=metric i j:=by by_cases H:i=j <;>simp [metric,H,eq_comm]
  unfold wickLorA wickLorB wickLorC
  simp_rw [E,F,metric_sum]
  simp [metric,pow_two,nsmul_eq_mul]

def quarticGraph(D:ℕ)(B:TraceBasis N ι)(b:ℂ):ℂ:=
  b^2/4*(wickColorA B*wickLorA D+wickColorB B*wickLorB D+wickColorC B*wickLorC D)

theorem physical_quartic(h:0<N)(B:TraceBasis N ι)(D:ℕ)(b:ℂ):
    quarticGraph D B b=(N:ℂ)*((N:ℂ)^2-1)*((D:ℂ)*((D:ℂ)-1)/4)*b^2:=by
  obtain ⟨X,Y,Z⟩:=wick_color_measured h B
  obtain ⟨A,J,C⟩:=wick_lorentz_measured D
  rw [quarticGraph,X,Y,Z,A,J,C]
  ring

#print axioms physical_quartic
end AdS5CFT4.Perturbative.ThermalHard
