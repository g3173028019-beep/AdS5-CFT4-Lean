import AdS5CFT4.Moduli.CoulombMultiPhotonConnection
import AdS5CFT4.SUSY.ClassicalSYMFermionJet
/-! Actual odd Grassmann coefficient connection under the same
arbitrary finite real compact diagonal Cartan background. Its
scalar root part is the original Yukawa connection; magnetic
charges cannot differ from the bosonic ones. -/
noncomputable section
namespace AdS5CFT4.Moduli.MultiPhoton
open Gauge Matrix Finset SUSY.ClassicalSYM SUSY.IIBSpin

theorem odd_diagonal {N:ℕ}{V:Type*}[AddCommGroup V][Module Smooth V]
    (b:Fin N→Smooth)(Z:OddColor N V)(i j:Fin N):
    oddComm (diagonal b) Z i j=(b i-b j)•Z i j:=by
  change ((∑k:Fin N,diagonal b i k • Z k j)-(∑k:Fin N,diagonal b k j • Z i k))=_
  simp only [Matrix.diagonal_apply,ite_smul,zero_smul]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq]
  simp [sub_smul]

theorem actual_odd_connection {N:ℕ}{V:Type*}[AddCommGroup V][Module Smooth V]
    (B:Fin N→ℝ)(x:Positions N)(j:Label)(Z:OddColor N V)(a b:Fin N):
    oddComm (background B x j) Z a b=
      oneConn (bdiff B a b) (displacement x a b) j • Z a b:=by
  rw [background,odd_diagonal,oneConn_diff]

theorem actual_odd_root_jet {N:ℕ}{K:Type*}(B:Fin N→ℝ)(x:Positions N)
    (ψ:OddSpin N (CoeffOdd Smooth K))(i:I10)(s:S32)(a b:Fin N)(k:K):
    covJet (background B x) ψ (reducedJet continuum ψ) i s a b k=
      rootD (bdiff B a b) (displacement x a b) (labelEquiv i) (ψ s a b k):=by
  simp only [covJet,Pi.add_apply,Matrix.add_apply,adjointOdd]
  rw [actual_odd_connection]
  cases h:labelEquiv i <;>simp [reducedJet,h,jetSpin,jetOdd,rootD,baseD,Pi.smul_apply,smul_eq_mul]

#print axioms actual_odd_connection
#print axioms actual_odd_root_jet
end AdS5CFT4.Moduli.MultiPhoton
