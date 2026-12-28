import AdS5CFT4.Moduli.CoulombLandauOriginal
import AdS5CFT4.Moduli.CoulombBlockTruncation
/-! Complete the selected normalizable charged W polarization to
an actual compact real 2-color perturbation, not independent
complex color directions. Extract its literal Q4 of the original
bosonic gauge and scalar action, retaining all original terms.
-/
noncomputable section
namespace AdS5CFT4.Moduli.LandauW
open Gauge Matrix Complex Finset CoulombBlock
open scoped Matrix BigOperators

theorem star_const(z:ℂ):star (const z)=const (star z):=by ext p;rfl
@[simp] theorem star_coord(i:Space):star (coord i)=coord i:=by
  ext p;change star ((p i:ℂ))=(p i:ℂ);simp
@[simp] theorem star_iC:star iC= -iC:=by rw [iC,star_const,Complex.star_def,Complex.conj_I,const_neg]
@[simp] theorem star_hB(B:ℝ):star (hB B)=hB B:=by rw [hB,star_const];simp
@[simp] theorem star_mC(M:ℝ):star (mC M)=mC M:=by rw [mC,star_const];simp

theorem anti_conn(B M:ℝ)(j:Label):star (magConn B M j)= -magConn B M j:=by
  unfold magConn
  split_ifs <;>simp [star_mul] <;>ring

theorem baseD_star(j:Label)(f:Smooth):baseD continuum j (star f)=star (baseD continuum j f):=by
  cases j <;>simp [baseD];exact smoothD_star _ _

def reverseCov(B M:ℝ)(j:Label)(f:Smooth):Smooth:=baseD continuum j f-f*magConn B M j

theorem reverse_compact(B M:ℝ)(j:Label)(f:Smooth):reverseCov B M j (-star f)= -star (scalarCov B M j f):=by
  rw [reverseCov,map_neg,baseD_star,scalarCov,star_add,star_mul,anti_conn];ring

def lowerMode(B ε:ℝ)(j:Label):Rect 1 1 Smooth:=oneMat (-star (vectorPacket B ε j))

theorem literal_reverse_unit_root(B M:ℝ)(j:Label)(f:Smooth):
    rectCoupled continuum neutralBlock (physicalBlock B M) j (oneMat f)=oneMat (reverseCov B M j f):=by
  unfold rectCoupled rectAdj physicalBlock neutralBlock reverseCov rectBaseD
  rw [Matrix.zero_mul,zero_sub,←oneMat_mul]
  change oneMat (baseD continuum j f)+ -oneMat (f*magConn B M j)=_
  rw [←sub_eq_add_neg,←oneMat_sub]

theorem true_root_compact(e:Fin 1⊕Fin 1≃Fin (1+1))(B ε:ℝ)(j:Label):
    (heavy e (rootMode B ε) (lowerMode B ε) j)ᴴ= -heavy e (rootMode B ε) (lowerMode B ε) j:=by
  apply Matrix.ext;intro i k
  unfold heavy od CoulombBlock.lift
  change star (fromBlocks 0 (rootMode B ε j) (lowerMode B ε j) 0 (e.symm k) (e.symm i))=
    -(fromBlocks 0 (rootMode B ε j) (lowerMode B ε j) 0 (e.symm i) (e.symm k))
  cases e.symm i <;>cases e.symm k <;>simp [Matrix.fromBlocks,rootMode,lowerMode,oneMat]

theorem true_full_gauge_slice(e:Fin 1⊕Fin 1≃Fin (1+1))(B M ε:ℝ):
    fixDiv continuum (light e (physicalBlock B M) neutralBlock) (heavy e (rootMode B ε) (lowerMode B ε))=0:=by
  unfold fixDiv heavy rootMode lowerMode
  simp_rw [literal_bifundamental,literal_unit_root,literal_reverse_unit_root,reverse_compact,od_sum,←oneMat_sum]
  rw [physical_transverse,Finset.sum_neg_distrib,←star_sum,physical_transverse,star_zero,neg_zero]
  exact od_zero e

def upperCurv(B M ε:ℝ)(i j:Label):Smooth:=scalarCov B M i (vectorPacket B ε j)-scalarCov B M j (vectorPacket B ε i)

theorem literal_heavy_curv(e:Fin 1⊕Fin 1≃Fin (1+1))(B M ε:ℝ)(i j:Label):
    tangentTensor continuum (light e (physicalBlock B M) neutralBlock) (heavy e (rootMode B ε) (lowerMode B ε)) i j=
      od e (oneMat (upperCurv B M ε i j)) (oneMat (-star (upperCurv B M ε i j))):=by
  rw [linear_tensor_off]
  unfold rootMode lowerMode upperCurv
  rw [literal_unit_root,literal_unit_root,literal_reverse_unit_root,literal_reverse_unit_root,reverse_compact,reverse_compact,←oneMat_sub,←oneMat_sub]
  congr 2
  rw [star_sub];ring

theorem trace_oneMat(f:Smooth):(oneMat f).trace=f:=by simp [Matrix.trace,oneMat]

theorem pair_oneMat(f g:Smooth):pair (oneMat f) (oneMat g)=f*g:=by rw [pair,←oneMat_mul,trace_oneMat]

theorem actual_compact_pair(e:Fin 1⊕Fin 1≃Fin (1+1))(f:Smooth):
    pair (od e (oneMat f) (oneMat (-star f))) (od e (oneMat f) (oneMat (-star f)))= -2*f*star f:=by
  rw [pair,od_od,trace_bd,←oneMat_mul,←oneMat_mul,trace_oneMat,trace_oneMat]
  ring

theorem actual_background_spin_pair(e:Fin 1⊕Fin 1≃Fin (1+1))(B M ε:ℝ)(i j:Label):
    pair (tensor continuum (light e (physicalBlock B M) neutralBlock) i j)
      (bracket (heavy e (rootMode B ε) (lowerMode B ε) i) (heavy e (rootMode B ε) (lowerMode B ε) j))=
    scalarField B M i j*(-vectorPacket B ε i*star (vectorPacket B ε j)+vectorPacket B ε j*star (vectorPacket B ε i)):=by
  rw [literal_block_field,literal_unit_curvature,literal_neutral_curvature,heavy_commutator_diag]
  unfold rootMode lowerMode
  rw [pair_bd,←oneMat_mul,←oneMat_mul,←oneMat_sub,pair_oneMat]
  simp [pair];ring

theorem actual_original_Q4(e:Fin 1⊕Fin 1≃Fin (1+1))(B M ε:ℝ):
    Q4 continuum (light e (physicalBlock B M) neutralBlock) (heavy e (rootMode B ε) (lowerMode B ε))=
      -(∑i,∑j,(2*scalarField B M i j*(-vectorPacket B ε i*star (vectorPacket B ε j)+vectorPacket B ε j*star (vectorPacket B ε i))+
        (-2)*upperCurv B M ε i j*star (upperCurv B M ε i j))):=by
  unfold Q4
  rw [true_full_gauge_slice]
  simp_rw [literal_heavy_curv,actual_compact_pair,actual_background_spin_pair]
  rw [show pair (0:Colour 2 Smooth) 0=0 by simp [pair],mul_zero,sub_zero]
  simp only [mul_assoc]
#print axioms true_root_compact
#print axioms true_full_gauge_slice
#print axioms actual_original_Q4
end AdS5CFT4.Moduli.LandauW
