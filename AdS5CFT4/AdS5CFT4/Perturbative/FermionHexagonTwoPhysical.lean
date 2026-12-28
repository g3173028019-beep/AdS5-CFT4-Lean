import AdS5CFT4.Perturbative.FermionHexagonReflection
import AdS5CFT4.Perturbative.FermionHexagonTwoPhase

/-! Bind the exact six-assignment phase algebra to the original
finite-g fermionic hexagon, its matrix source, and genuine reflected
momenta. All external rapidities are distinct so neither an internal
nor a cross hexagon is at its kinematic pole. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep FermionPartition
open scoped ComplexConjugate

def pairMom(p:ℝ)(i:Fin 2):ℝ:=if i=0 then p else -p
def bridgeWave(p:ℝ)(l:ℕ)(i:Fin 2):ℂ:=phase (pairMom p i*(l:ℝ))
def pairScatter(g p:ℝ)(i j:Fin 2):ℂ:=fermionPhysicalSource g (pairMom p i) (pairMom p j)
def crossHex(g p q:ℝ)(i j:Fin 2):ℂ:=fermionPhysicalHex g (pairMom p i) (pairMom q j)
def twoPhysicalB(g p q:ℝ)(l m:ℕ):ℂ:=
  partition (bridgeWave p l) (bridgeWave q m) (pairScatter g p) (pairScatter g q)
    (crossHex g p p) (crossHex g q q) (crossHex g p q) (crossHex g q p)

theorem pairMom_flip(p:ℝ)(i:Fin 2):pairMom p (1-i)= -pairMom p i:=by
  fin_cases i <;> simp [pairMom]

theorem wave_pair_unit(p:ℝ)(l:ℕ):bridgeWave p l 0*bridgeWave p l 1=1:=by
  unfold bridgeWave
  simp [pairMom]
  rw [←phase_add,add_neg_cancel]
  simp [phase]

theorem wave_pair_conj(p:ℝ)(l:ℕ)(i:Fin 2):conj (bridgeWave p l i)=bridgeWave p l (1-i):=by
  unfold bridgeWave
  rw [fermion_phase_conj,pairMom_flip,neg_mul]

theorem physical_fermion_unit {g p q:ℝ}(G:0<g)(P:Real.sin (p/2)≠0)(Q:Real.sin (q/2)≠0):
    ‖fermionPhysicalSource g p q‖=1:=by
  rw [actual_fermionic_source G.ne' P Q];exact fermionFactor_unit _ _

theorem physical_fermion_inverse_conj {g p q:ℝ}(G:0<g)(P:Real.sin (p/2)≠0)(Q:Real.sin (q/2)≠0):
    conj (fermionPhysicalSource g p q)=(fermionPhysicalSource g p q)⁻¹:=by
  have N:fermionPhysicalSource g p q≠0:=norm_pos_iff.mp (by rw [physical_fermion_unit G P Q];norm_num)
  rw [←one_div]
  apply (eq_div_iff N).mpr
  rw [Complex.conj_mul',physical_fermion_unit G P Q]
  norm_num

theorem physical_cross_reflection {g p q:ℝ}(G:0<g)
    (P:∀i:Fin 2,Real.sin (pairMom p i/2)≠0)
    (Q:∀i:Fin 2,Real.sin (pairMom q i/2)≠0)
    (D:∀i j:Fin 2,rapidity g (pairMom p i)≠rapidity g (pairMom q j))
    (i j:Fin 2):conj (crossHex g p q i j)= -crossHex g p q (1-i) (1-j):=by
  unfold crossHex
  rw [pairMom_flip,pairMom_flip,fermion_hex_reflection G (P i) (Q j) (D i j),neg_neg]

theorem internal_phase_actual {g p:ℝ}(G:0<g)
    (P:Real.sin (p/2)≠0)(Q:Real.sin (-p/2)≠0)(D:rapidity g p≠rapidity g (-p)):
    conj (crossHex g p p 1 0)= -(pairScatter g p 0 1)*crossHex g p p 1 0:=by
  have R:=fermion_hex_reflection G Q P D.symm
  rw [neg_neg] at R
  have W:=actual_physical_fermion_watson G P Q D
  have N:=fermion_hex_nonzero G Q P D.symm
  have E:fermionPhysicalHex g p (-p)=fermionPhysicalSource g p (-p)*fermionPhysicalHex g (-p) p:=
    (div_eq_iff N).mp W
  simp [crossHex,pairScatter,pairMom]
  linear_combination R-E

theorem physical_partition_phase {g p q:ℝ}(G:0<g)
    (P:∀i:Fin 2,Real.sin (pairMom p i/2)≠0)
    (Q:∀i:Fin 2,Real.sin (pairMom q i/2)≠0)
    (U:rapidity g p≠rapidity g (-p))(V:rapidity g q≠rapidity g (-q))
    (D:∀i j:Fin 2,rapidity g (pairMom p i)≠rapidity g (pairMom q j))
    (l m:ℕ):
    (pairScatter g p 0 1*pairScatter g q 0 1)*conj (twoPhysicalB g p q l m)=twoPhysicalB g p q l m:=by
  have P0:Real.sin (p/2)≠0:=by simpa [pairMom] using P 0
  have P1:Real.sin (-p/2)≠0:=by simpa [pairMom] using P 1
  have Q0:Real.sin (q/2)≠0:=by simpa [pairMom] using Q 0
  have Q1:Real.sin (-q/2)≠0:=by simpa [pairMom] using Q 1
  have SU:conj (pairScatter g p 0 1)=(pairScatter g p 0 1)⁻¹:=physical_fermion_inverse_conj G P0 P1
  have SV:conj (pairScatter g q 0 1)=(pairScatter g q 0 1)⁻¹:=physical_fermion_inverse_conj G Q0 Q1
  have SN:pairScatter g p 0 1≠0:=norm_pos_iff.mp (by change 0<‖fermionPhysicalSource g p (-p)‖;rw [physical_fermion_unit G P0 P1];norm_num)
  have TN:pairScatter g q 0 1≠0:=norm_pos_iff.mp (by change 0<‖fermionPhysicalSource g q (-q)‖;rw [physical_fermion_unit G Q0 Q1];norm_num)
  have UN:crossHex g p p 1 0≠0:=fermion_hex_nonzero G P1 P0 U.symm
  have VN:crossHex g q q 1 0≠0:=fermion_hex_nonzero G Q1 Q0 V.symm
  have X:=physical_cross_reflection G P Q D
  have Y:=physical_cross_reflection G Q P (fun i j=>(D j i).symm)
  unfold twoPhysicalB
  rw [actual_six_partitions _ _ _ _ _ _ _ _ (wave_pair_unit p l) (wave_pair_unit q m)]
  apply six_term_phase _ _ _ _ _ _ _ _
  · exact wave_pair_conj p l 0
  · exact wave_pair_conj p l 1
  · exact wave_pair_conj q m 0
  · exact wave_pair_conj q m 1
  · exact SU
  · exact SV
  · exact SN
  · exact TN
  · exact UN
  · exact VN
  · exact internal_phase_actual G P0 P1 U
  · exact internal_phase_actual G Q0 Q1 V
  · exact X 0 0
  · exact X 0 1
  · exact X 1 0
  · exact X 1 1
  · exact Y 0 0
  · exact Y 0 1
  · exact Y 1 0
  · exact Y 1 1

#print axioms physical_partition_phase
end AdS5CFT4.Perturbative.BetheFiniteG
