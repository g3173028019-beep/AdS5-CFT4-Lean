import AdS5CFT4.Perturbative.Bethe334TraceRead

/-! Literal cyclic trace readout of the same measured length-4
two-impurity spin wave. The coefficient 4z(alt−adj) is not
fitted to the three-point Wick answer: all six ordered site
pairs are read independently, using actual trace cyclicity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Bethe334
open Complex Matrix Finset
open AdS5CFT4.Perturbative.BetheTwo (Sites GapPositions gapPositions siteWave)
open AdS5CFT4.Perturbative.BMN.TwoLoop (modeF phase_pow)
open AdS5CFT4.Protected.Nonextremal334 (Label field)
open scoped Classical

def siteFlavor(p:Sites 4)(i:Fin 4):Fin 3:=
  if i=p.val.1∨i=p.val.2 then 1 else 2
def siteTrace{N:ℕ}(p:Sites 4)(X:Label N→ℂ):ℂ:=
  trace (field X (siteFlavor p 0)*field X (siteFlavor p 1)*
    field X (siteFlavor p 2)*field X (siteFlavor p 3))

lemma trace_rot1{N:ℕ}(A B C D:Matrix (Fin N) (Fin N) ℂ):
    trace (A*B*C*D)=trace (B*C*D*A):=by
  rw [show A*B*C*D=A*(B*C*D) by simp [Matrix.mul_assoc],Matrix.trace_mul_comm]
lemma trace_rot2{N:ℕ}(A B C D:Matrix (Fin N) (Fin N) ℂ):
    trace (A*B*C*D)=trace (C*D*A*B):=by
  rw [trace_rot1 A B C D,trace_rot1 B C D A]
lemma trace_rot3{N:ℕ}(A B C D:Matrix (Fin N) (Fin N) ℂ):
    trace (A*B*C*D)=trace (D*A*B*C):=by
  rw [trace_rot2 A B C D,trace_rot1 C D A B]

theorem siteTrace_flat{N:ℕ}(i j:Fin 4)(h:i<j)(X:Label N→ℂ):
    siteTrace ⟨(i,j),h⟩ X=Ctrace (decide ((j:ℕ)-(i:ℕ)=2)) X:=by
  have H:∀i j:Fin 4,i<j→(i=0∧j=1)∨(i=0∧j=2)∨(i=0∧j=3)∨(i=1∧j=2)∨(i=1∧j=3)∨(i=2∧j=3):=by decide +kernel
  rcases H i j h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have E:siteFlavor ⟨((0:Fin 4),(1:Fin 4)),h⟩=![1,1,2,2]:=by
      funext k;fin_cases k <;>simp [siteFlavor]
    rw [siteTrace,E]
    rfl
  · have E:siteFlavor ⟨((0:Fin 4),(2:Fin 4)),h⟩=![1,2,1,2]:=by
      funext k;fin_cases k <;>simp [siteFlavor]
    rw [siteTrace,E]
    rfl
  · have E:siteFlavor ⟨((0:Fin 4),(3:Fin 4)),h⟩=![1,2,2,1]:=by
      funext k;fin_cases k <;>simp [siteFlavor]
    rw [siteTrace,E]
    exact trace_rot3 (field X 1) (field X 2) (field X 2) (field X 1)
  · have E:siteFlavor ⟨((1:Fin 4),(2:Fin 4)),h⟩=![2,1,1,2]:=by
      funext k;fin_cases k <;>simp [siteFlavor]
    rw [siteTrace,E]
    exact trace_rot1 (field X 2) (field X 1) (field X 1) (field X 2)
  · have E:siteFlavor ⟨((1:Fin 4),(3:Fin 4)),h⟩=![2,1,2,1]:=by
      funext k;fin_cases k <;>simp [siteFlavor]
    rw [siteTrace,E]
    exact trace_rot1 (field X 2) (field X 1) (field X 2) (field X 1)
  · have E:siteFlavor ⟨((2:Fin 4),(3:Fin 4)),h⟩=![2,2,1,1]:=by
      funext k;fin_cases k <;>simp [siteFlavor]
    rw [siteTrace,E]
    exact trace_rot2 (field X 2) (field X 2) (field X 1) (field X 1)

theorem siteTrace_gap{N:ℕ}(q:GapPositions 2)(X:Label N→ℂ):
    siteTrace ((gapPositions 2).symm q) X=Ctrace (decide ((q.1:ℕ)=1)) X:=by
  let p:Sites 4:=(gapPositions 2).symm q
  change siteTrace p X=_
  rw [show p=⟨(p.val.1,p.val.2),p.property⟩ from by cases p; rfl,siteTrace_flat]
  have E:((p.val.2:ℕ)-(p.val.1:ℕ)=2)↔(q.1:ℕ)=1:=by
    change ((q.2:ℕ)+(q.1:ℕ)+1-(q.2:ℕ)=2)↔(q.1:ℕ)=1
    omega
  simp only [E]

theorem wave_gap(z:ℂ)(q:GapPositions 2):
    siteWave 2 z ((gapPositions 2).symm q)=modeF z q.1:=by
  unfold siteWave
  congr 1
  change (q.2:ℕ)+(q.1:ℕ)+1-(q.2:ℕ)-1=(q.1:ℕ)
  omega

def physicalParent{N:ℕ}(z:ℂ)(X:Label N→ℂ):ℂ:=∑p:Sites 4,siteWave 2 z p*siteTrace p X

theorem literal_wave_parent{N:ℕ}(z:ℂ)(Z:z≠0)(per:z^3=1)(NZ:z≠1)(X:Label N→ℂ):
    physicalParent z X=parentOp z X:=by
  have I:z⁻¹=z^2:=by
    calc z⁻¹=z⁻¹*1:=by rw [mul_one]
      _=z⁻¹*z^3:=by rw [per]
      _=z^2:=by field_simp [Z]
  have P:z^2+z+1=0:=by
    have H:(z-1)*(z^2+z+1)=0:=by linear_combination per
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr NZ)
  have Q:(z⁻¹)^2=z:=by
    rw [I,←pow_mul]
    norm_num
    rw [show 4=3+1 by decide,pow_succ,per,one_mul]
  have W0:modeF z 0= -z:=by rw [phase_pow Z];simp [I];linear_combination P
  have W1:modeF z 1=2*z:=by rw [phase_pow Z];simp only [pow_one,←pow_two,Q];ring
  have W2:modeF z 2= -z:=by
    rw [phase_pow Z,←pow_succ,inv_pow,per,inv_one]
    linear_combination P
  unfold physicalParent parentOp
  rw [←Equiv.sum_comp (gapPositions 2).symm]
  simp_rw [wave_gap,siteTrace_gap]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  rw [Fin.sum_univ_three]
  norm_num [W0,W1,W2]
  ring
#print axioms literal_wave_parent
end AdS5CFT4.Perturbative.Bethe334
