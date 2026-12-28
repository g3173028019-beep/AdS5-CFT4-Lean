import AdS5CFT4.Moduli.CoulombLandauCompactFields
/-! Unlike the previous noncommuting Pauli block, the externally
specified constant magnetic Coulomb background solves all local
classical source-free equations on the actual R4 chart. Its
infinite total background energy is not the finite relative
quadratic variation computed on localized W packets. -/
noncomputable section
namespace AdS5CFT4.Moduli.LandauW
open Gauge Matrix Complex Finset CoulombBlock
open scoped Matrix BigOperators

theorem actual_compact_background(e:Fin 1⊕Fin 1≃Fin (1+1))(B M:ℝ):
    isCompact (light e (physicalBlock B M) neutralBlock):=by
  intro j;apply Matrix.ext;intro i k
  unfold light bd CoulombBlock.lift physicalBlock neutralBlock
  change star (fromBlocks (oneMat (magConn B M j)) 0 0 0 (e.symm k) (e.symm i))=
    -(fromBlocks (oneMat (magConn B M j)) 0 0 0 (e.symm i) (e.symm k))
  cases e.symm i <;>cases e.symm k <;>simp [Matrix.fromBlocks,oneMat,anti_conn]

theorem abelian_coupled(B M:ℝ)(i:Label)(f:Smooth):
    coupled continuum (physicalBlock B M) i (oneMat f)=oneMat (baseD continuum i f):=by
  rw [coupled,oneMat_der]
  unfold physicalBlock bracket
  rw [←oneMat_mul,←oneMat_mul,mul_comm f (magConn B M i),sub_self,add_zero]

theorem actual_field_constant(B M:ℝ)(i j k:Label):baseD continuum i (scalarField B M j k)=0:=by
  rw [actual_scalar_field]
  unfold fieldExpected
  have d2:baseD continuum i (2:Smooth)=0:=by
    rw [show (2:Smooth)=1+1 by ring,map_add];cases i <;>simp [baseD,continuum.one']
  split_ifs <;>simp [dbase_mul,d2]

theorem actual_ab_euler(B M:ℝ)(j:Label):euler continuum (fun _=>1) (physicalBlock B M) j=0:=by
  simp_rw [euler,one_smul,literal_unit_curvature,abelian_coupled,actual_field_constant]
  rw [show oneMat (0:Smooth)=0 by rfl]
  simp

theorem actual_neutral_euler(j:Label):euler continuum (fun _=>1) neutralBlock j=0:=by
  simp [euler,neutralBlock,tensor,coupled,bracket]

theorem actual_original_magnetic_EOM(e:Fin 1⊕Fin 1≃Fin (1+1))(B M:ℝ):
    ∀j,euler continuum (fun _=>1) (light e (physicalBlock B M) neutralBlock) j=0:=
  block_dynamics continuum e (physicalBlock B M) neutralBlock (fun _=>1) (actual_ab_euler B M) actual_neutral_euler
#print axioms actual_compact_background
#print axioms actual_original_magnetic_EOM
end AdS5CFT4.Moduli.LandauW
