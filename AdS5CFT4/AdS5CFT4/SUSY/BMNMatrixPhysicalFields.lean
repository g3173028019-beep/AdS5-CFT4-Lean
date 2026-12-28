import AdS5CFT4.SUSY.BMNMatrixPolynomialRing
/-! Actual scalar, fermionic and field-strength matrices with
entries in the full polynomial algebra, and their exact Q and
parity actions in that same algebra. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Finset Matrix
open scoped Classical BigOperators
abbrev Letter:=(Fl⊕Fl)⊕Unit

def eEmbed (N:ℕ):E N→+*Poly N:=AddMonoidAlgebra.singleZeroRingHom
def φP (N:ℕ) (m:Fl):PMat N:=(eEmbed N).mapMatrix (φE N m)
def ψP (N:ℕ) (m:Fl):PMat N:=(eEmbed N).mapMatrix (ψE N m)
def fP (N:ℕ):PMat N:=fun i j=>⟨Finsupp.single (Finsupp.single (i,j) 1) 1⟩
def field (N:ℕ):Letter→PMat N
  | .inl (.inl m)=>φP N m
  | .inl (.inr m)=>ψP N m
  | .inr _=>fP N

lemma matrix_phi_embed (N:ℕ) (m:Fl):
    φP N m=(algebraMap (R N) (Poly N)).mapMatrix (φ N m):=by
  rfl

theorem mat_Q_phi (N:ℕ) (m:Fl):matQ N (φP N m)=0:=by
  apply Matrix.ext
  intro i j
  change (⟨Q N (Finsupp.single 0 (algebraMap (R N) (E N) (MvPolynomial.X (m,i,j))))⟩:Poly N)=0
  rw [Q_φ_read]
  rfl

theorem mat_Q_psi (N:ℕ) (m:Fl):matQ N (ψP N m)=br (φP N (m+1)) (φP N (m+2)):=by
  have H:matQ N (ψP N m)=(algebraMap (R N) (Poly N)).mapMatrix (qMat N m):=by
    apply Matrix.ext
    intro i j
    change (⟨Q N (Finsupp.single 0 (ψ N (m,i,j)))⟩:Poly N)=_
    rw [Q_ψ_read]
    rfl
  simp only [H,qMat,br,map_sub,map_mul,←matrix_phi_embed]

theorem mat_Q_f (N:ℕ):matQ N (fP N)=∑m:Fl,br (φP N m) (ψP N m):=by
  have H:matQ N (fP N)=(eEmbed N).mapMatrix (qFMat N):=by
    apply Matrix.ext
    intro i j
    change (⟨Q N (Finsupp.single (Finsupp.single (i,j) 1) 1)⟩:Poly N)=_
    rw [Q_f_matrix_read]
    rfl
  rw [H,qFMat,map_sum]
  apply sum_congr rfl
  intro m _
  rw [br,map_sub,map_mul,map_mul]
  rfl

def letterParity (N:ℕ):Letter→R N
  | .inl (.inr _) => -1
  | _ => 1

theorem actual_field_parity (N:ℕ) (l:Letter):matParity N (field N l)=letterParity N l • field N l := by
  apply Matrix.ext
  intro i j
  rcases l with (m|m)|u
  · change (⟨BMNGeneric.parity (Finsupp.single 0 (algebraMap (R N) (E N) (MvPolynomial.X (m,i,j))))⟩:Poly N)=_
    simp only [BMNGeneric.parity_read,BMNGeneric.parityE.commutes,letterParity,field,one_smul]
    rfl
  · change (⟨BMNGeneric.parity (Finsupp.single 0 (ψ N (m,i,j)))⟩:Poly N)=_
    simp only [BMNGeneric.parity_read,ψ,BMNGeneric.parity_ι]
    change (⟨Finsupp.single 0 (-ψ N (m,i,j))⟩:Poly N)=(-1:R N) • ⟨Finsupp.single 0 (ψ N (m,i,j))⟩
    rw [Finsupp.single_neg,neg_one_smul]
    rfl
  · change (⟨BMNGeneric.parity (Finsupp.single (Finsupp.single (i,j) 1) 1)⟩:Poly N)=_
    rw [BMNGeneric.parity_read,map_one]
    simp only [letterParity,field,one_smul]
    rfl

#print axioms mat_Q_phi
#print axioms mat_Q_psi
#print axioms mat_Q_f
#print axioms actual_field_parity
end AdS5CFT4.SUSY.BMNMatrix
