import AdS5CFT4.Moduli.CoulombStaticRootCharge
/-! Each pair a<b is exactly one independent complex off-diagonal
entry on the Hermitian real slice. The reverse orientation is fixed
by conjugation. This avoids a factor of two in the one-loop Gaussian
determinant; no arbitrary ordering of physical color charges assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.MultiPhoton
open Matrix Finset
open scoped Matrix BigOperators

abbrev RootPair(N:ℕ):= {r:Fin N×Fin N // r.1<r.2}

def offFill {N:ℕ}(z:RootPair N→ℂ):Color N:=fun a b=>
  if h:a<b then z ⟨(a,b),h⟩ else
  if k:b<a then star (z ⟨(b,a),k⟩) else 0

theorem fill_diag {N:ℕ}(z:RootPair N→ℂ)(a:Fin N):offFill z a a=0:=by
  simp [offFill]
theorem fill_hermitian {N:ℕ}(z:RootPair N→ℂ):(offFill z).IsHermitian:=by
  unfold Matrix.IsHermitian
  ext a b
  rw [Matrix.conjTranspose_apply]
  unfold offFill
  rcases lt_trichotomy a b with h|h|h
  · simp [h,not_lt_of_gt h]
  · subst b;simp
  · simp [h,not_lt_of_gt h]

def offRead {N:ℕ}(A:Color N)(r:RootPair N):ℂ:=A r.1.1 r.1.2

theorem read_fill {N:ℕ}(z:RootPair N→ℂ):offRead (offFill z)=z:=by
  funext r
  exact dif_pos r.property

theorem fill_read {N:ℕ}(A:Color N)(h:A.IsHermitian)(D:∀a,A a a=0):
    offFill (offRead A)=A:=by
  ext a b
  unfold offFill offRead
  rcases lt_trichotomy a b with e|e|e
  · simp [e]
  · subst b;simp [D]
  · simp [e,not_lt_of_gt e,h.apply a b]

def offHermitianEquiv(N:ℕ):(RootPair N→ℂ)≃
    {A:Color N // A.IsHermitian ∧ ∀ a,A a a=0} where
  toFun z:=⟨offFill z,fill_hermitian z,fill_diag z⟩
  invFun A:=offRead A.1
  left_inv:=read_fill
  right_inv A:=Subtype.ext (fill_read A.1 A.2.1 A.2.2)

#print axioms offHermitianEquiv
end AdS5CFT4.Moduli.MultiPhoton
