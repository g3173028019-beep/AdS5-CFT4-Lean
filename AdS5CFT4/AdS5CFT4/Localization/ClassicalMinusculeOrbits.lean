import AdS5CFT4.Localization.ClassicalMagneticDuality
/-! Selected complete minuscule weight lists for the dual vector and
spin representations, and the actual root evaluations. The global
form admitting the magnetic cocharacter, representation character
identification, and absence of extra monopole screening for minuscule
weights are the physical localization inputs. -/
open Real Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.ClassicalMagnetic

def signR(b:Bool):ℝ:=if b then 1 else -1
def vector{N:ℕ}(p:Fin N×Bool):cartan N:=fun i↦if i=p.1 then signR p.2 else 0
def half{N:ℕ}(σ:Fin N→Bool):cartan N:=fun i↦signR (σ i)/2
def shortRootValue(r:ℝ):Prop:=r=-1 ∨ r=0 ∨ r=1
def pairMin{N:ℕ}(B:cartan N):Prop:=
  ∀i j,i≠j→shortRootValue (B j-B i) ∧ shortRootValue (B j+B i)
def minuscule{N:ℕ}(f:Family)(B:cartan N):Prop:=
  pairMin B ∧ (match f with
    | .B =>∀i,shortRootValue (B i)
    | .C =>∀i,shortRootValue (2*B i)
    | .D =>True)
lemma vector_pair{N:ℕ}(p:Fin N×Bool):pairMin (vector p):=by
  intro i j H
  by_cases I:i=p.1
  · have J:j≠p.1:=fun x↦H (I.trans x.symm)
    cases T:p.2 <;>norm_num [vector,I,J,signR,T,shortRootValue]
  · by_cases J:j=p.1
    · cases T:p.2 <;>norm_num [vector,I,J,signR,T,shortRootValue]
    · norm_num [vector,I,J,shortRootValue]
lemma half_pair{N:ℕ}(σ:Fin N→Bool):pairMin (half σ):=by
  intro i j _
  cases I:σ i <;>cases J:σ j <;>norm_num [half,signR,I,J,shortRootValue]
theorem B_vector{N:ℕ}(p:Fin N×Bool):minuscule .B (vector p):=by
  refine ⟨vector_pair p,?_⟩
  intro i
  by_cases I:i=p.1
  · cases T:p.2 <;>norm_num [vector,signR,I,T,shortRootValue]
  · simp [vector,I,shortRootValue]
theorem C_spin{N:ℕ}(σ:Fin N→Bool):minuscule .C (half σ):=by
  refine ⟨half_pair σ,?_⟩
  intro i
  cases I:σ i <;>norm_num [half,signR,I,shortRootValue]
theorem D_vector{N:ℕ}(p:Fin N×Bool):minuscule .D (vector p):=⟨vector_pair p,trivial⟩
theorem D_spin{N:ℕ}(σ:Fin N→Bool):minuscule .D (half σ):=⟨half_pair σ,trivial⟩

def chirality{N:ℕ}(σ:Fin N→Bool):ℕ:=((univ.filter fun i↦σ i=true).card)%2
def Spin{N:ℕ}(η:Bool):Type:={σ:Fin N→Bool//chirality σ=(if η then 1 else 0)}
instance spinFintype(N:ℕ)(η:Bool):Fintype (Spin (N:=N) η):=by
  unfold Spin
  classical
  infer_instance

def spinOrbit{N:ℕ}(η:Bool)(σ:Spin (N:=N) η):cartan N:=half σ.val
theorem D_spin_signs{N:ℕ}(η:Bool)(σ:Spin (N:=N) η):
    minuscule .D (spinOrbit η σ):=D_spin σ.val
theorem vector_count(N:ℕ):Fintype.card (Fin N×Bool)=2*N:=by simp;omega
theorem full_spin_count(N:ℕ):Fintype.card (Fin N→Bool)=2^N:=by simp

theorem S_B_to_C_vector(N:ℕ)(χ:ℝ){y:ℝ}(Y:0<y):
    magneticOrbit .B (vector (N:=N)) χ y=
      electricOrbit .C (vector (N:=N)) (dualY .B χ y):=S_orbit .B _ χ Y
theorem S_C_to_B_spin(N:ℕ)(χ:ℝ){y:ℝ}(Y:0<y):
    magneticOrbit .C (half (N:=N)) χ y=
      electricOrbit .B (half (N:=N)) (dualY .C χ y):=S_orbit .C _ χ Y
theorem S_D_vector(N:ℕ)(χ:ℝ){y:ℝ}(Y:0<y):
    magneticOrbit .D (vector (N:=N)) χ y=
      electricOrbit .D (vector (N:=N)) (dualY .D χ y):=S_orbit .D _ χ Y
theorem S_D_spin(N:ℕ)(η:Bool)(χ:ℝ){y:ℝ}(Y:0<y):
    magneticOrbit .D (spinOrbit (N:=N) η) χ y=
      electricOrbit .D (spinOrbit (N:=N) η) (dualY .D χ y):=S_orbit .D _ χ Y
#print axioms B_vector
#print axioms C_spin
#print axioms D_spin_signs
#print axioms S_B_to_C_vector
#print axioms S_C_to_B_spin
#print axioms S_D_spin
end AdS5CFT4.Localization.ClassicalMagnetic
