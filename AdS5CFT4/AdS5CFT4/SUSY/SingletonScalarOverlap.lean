import AdS5CFT4.SUSY.SingletonCyclic

/-! Positive-adjoint consequence of scalar cyclicity. A nonzero
invariant physical submodule closed under the three lowered
generators cannot be orthogonal to the scalar sector. This
does not assume closure of a Hilbert completion or assert
irreducibility from a character count alone. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton

def perpTo(M:Submodule ℂ Fock):Submodule ℂ Fock where
 carrier:={v|∀w∈M,gram v w=0}
 zero_mem':=by intro w hw;simp [gram]
 add_mem':=by
  intro u v hu hv w hw
  rw [gram_add_left,hu w hw,hv w hw,add_zero]
 smul_mem':=by
  intro z u hu w hw
  rw [gram_smul_left,hu w hw,mul_zero]

theorem scalar_overlap(M:Submodule ℂ Fock)
 (kstable:∀i j v,v∈M→K i j v∈M)
 (sstable:∀i a v,v∈M→S i a v∈M)
 (sbstable:∀i a v,v∈M→Sbar i a v∈M)
 (w:Fock)(hw:w∈M)(h0:w≠0)(hp:physical w):
 ∃s:Finset (Fin 4),s.card=2∧∃v∈M,gram (basis (0,s)) v≠0:=by
 by_contra! h
 have seed(s:Finset (Fin 4))(hs:s.card=2):basis (0,s)∈perpTo M:=by
  exact h s hs
 have pstable(i j:Fin 2)(v:Fock)(hv:v∈perpTo M):P i j v∈perpTo M:=by
  intro u hu
  rw [P_adjoint i j]
  exact hv _ (kstable i j u hu)
 have qstable(i:Fin 2)(a:Fin 4)(v:Fock)(hv:v∈perpTo M):Q i a v∈perpTo M:=by
  intro u hu
  rw [Q_adjoint i a]
  exact hv _ (sstable i a u hu)
 have qbstable(i:Fin 2)(a:Fin 4)(v:Fock)(hv:v∈perpTo M):Qbar i a v∈perpTo M:=by
  intro u hu
  rw [Qbar_adjoint i a]
  exact hv _ (sbstable i a u hu)
 have W:w∈perpTo M:=every_physical (perpTo M) seed pstable qstable qbstable w hp
 have Z:gram w w=0:=W w hw
 have P:=gram_positive w h0
 rw [Z,Complex.zero_re] at P
 exact (lt_irrefl _ P)

#print axioms scalar_overlap
end AdS5CFT4.SUSY.Singleton
