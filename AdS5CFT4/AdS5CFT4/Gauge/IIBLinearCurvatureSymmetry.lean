import AdS5CFT4.Gauge.IIBLinearPalatini
/-! Normal-point Riemann tensor symmetries from the actual second
coordinate derivatives of the symmetric metric. No constant
curvature or Einstein hypothesis appears in this local identity. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear
open Matrix Real
open scoped BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def lowerRiemann(E:DDMat ι)(q i a b:ι):ℝ:=low (E a) q b i-low (E b) q a i

theorem Riemann_raised(G:Mat ι)(E:DDMat ι)(p i a b:ι):
    normalRiemann G E p i a b=∑q:ι,G⁻¹ p q*lowerRiemann E q i a b:=by
  unfold normalRiemann normalC gamma lowerRiemann
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro q _;ring

theorem lowerRiemann_explicit(E:DDMat ι)(mixed:∀a b i j,E a b i j=E b a i j)(q i a b:ι):
    lowerRiemann E q i a b=(E a i q b-E a q b i-E b i q a+E b q a i)/2:=by
  unfold lowerRiemann low
  rw [mixed a b q i]
  ring

theorem Riemann_first_anti(E:DDMat ι)
    (sym:∀a b i j,E a b i j=E a b j i)
    (mixed:∀a b i j,E a b i j=E b a i j)(q i a b:ι):
    lowerRiemann E q i a b= -lowerRiemann E i q a b:=by
  rw [lowerRiemann_explicit E mixed,lowerRiemann_explicit E mixed]
  rw [sym a q b i,sym b q a i,sym a i q b,sym b i q a]
  ring

theorem Riemann_last_anti(E:DDMat ι)(q i a b:ι):
    lowerRiemann E q i a b= -lowerRiemann E q i b a:=by
  unfold lowerRiemann;ring

theorem Riemann_pairs(E:DDMat ι)
    (sym:∀a b i j,E a b i j=E a b j i)
    (mixed:∀a b i j,E a b i j=E b a i j)(q i a b:ι):
    lowerRiemann E q i a b=lowerRiemann E a b q i:=by
  rw [lowerRiemann_explicit E mixed,lowerRiemann_explicit E mixed]
  rw [mixed a i q b,sym i a q b,mixed a q b i,sym q a b i,
    mixed b i q a,sym i b q a,mixed b q a i,sym q b a i]
  ring

theorem normal_background_Ricci(G:Mat ι)(E:DDMat ι)
    (sym:∀a b i j,E a b i j=E a b j i)(i j:ι):
    ricciJet G 0 E i j=∑k:ι,normalRiemann G E k i k j:=by
  simp only [ricciJet,gamma_zero,zero_mul,sub_self,Finset.sum_const_zero,add_zero,gammaPart,
    gammaVariation,low_zero,mul_zero,zero_add,normalRiemann]
  apply Finset.sum_congr rfl;intro k _
  change normalC G E k k i j-normalC G E j k i k=_
  rw [normalC_sym G E sym k k i j,normalC_sym G E sym j k i k]

theorem lower_curvature_Ricci(G:Mat ι)(E:DDMat ι)
    (sym:∀a b i j,E a b i j=E a b j i)(i j:ι):
    ricciJet G 0 E i j=∑k:ι,∑q:ι,G⁻¹ k q*lowerRiemann E q i k j:=by
  rw [normal_background_Ricci G E sym]
  simp_rw [Riemann_raised]

#print axioms Riemann_raised
#print axioms Riemann_first_anti
#print axioms Riemann_pairs
#print axioms lower_curvature_Ricci
end AdS5CFT4.Gauge.IIBLinear
