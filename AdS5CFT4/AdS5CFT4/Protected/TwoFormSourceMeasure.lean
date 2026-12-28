import AdS5CFT4.Protected.ProcaSourceMass
import AdS5CFT4.Protected.TensorSourceMass
/-! The genuine Euclidean boundary source mass for the covariant
antisymmetric two-form inversion kernel. Unlike the spin-two
symmetric kernel, the fourth moment cancels identically before
integration. The result is ∆(∆−1)/π^2 rather than the vector or
symmetric tensor normalization. This is an actual source measure,
not a choice of the IIB kinetic normalization or full Green proof. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TwoFormSource
open Real MeasureTheory Filter
open MaxwellSource
def antiId(i j a b:Idx):ℝ:=eta i a*eta j b-eta i b*eta j a
def reflector(u:E4)(i j:Idx):ℝ:=eta i j-2*u i*u j/(1+‖u‖^2)
def normC(k:ℕ):ℝ:=(k:ℝ)*((k:ℝ)-1)/π^2
def raw(k:ℕ)(i j a b:Idx)(u:E4):ℝ:=
 scalar k u*(reflector u i a*reflector u j b-reflector u i b*reflector u j a)
def profile(k:ℕ)(i j a b:Idx)(u:E4):ℝ:=normC k*raw k i j a b u
lemma expanded(k:ℕ)(i j a b:Idx)(u:E4):
 raw k i j a b u=antiId i j a b*scalar k u-2*
   (eta i a*ProcaSource.moment k j b u+eta j b*ProcaSource.moment k i a u-
    eta i b*ProcaSource.moment k j a u-eta j a*ProcaSource.moment k i b u):=by
 unfold raw reflector antiId ProcaSource.moment scalar
 rw [pow_succ];field_simp [show 0<1+‖u‖^2 by positivity] <;>ring
lemma moment_mixL1{k:ℕ}(hk:2<(k:ℝ))(i j a b:Idx):
 Integrable (fun u=>eta i a*ProcaSource.moment k j b u+eta j b*ProcaSource.moment k i a u-
    eta i b*ProcaSource.moment k j a u-eta j a*ProcaSource.moment k i b u):=
 (((ProcaSource.momentL1 hk j b).const_mul _).add ((ProcaSource.momentL1 hk i a).const_mul _)).sub
 ((ProcaSource.momentL1 hk j a).const_mul _) |>.sub ((ProcaSource.momentL1 hk i b).const_mul _)
lemma profileL1{k:ℕ}(hk:2<(k:ℝ))(i j a b:Idx):Integrable (profile k i j a b):=by
 unfold profile
 simp_rw [expanded]
 exact (((scalarL1 k hk).const_mul _).sub ((moment_mixL1 hk i j a b).const_mul _)).const_mul _
lemma moment_all{k:ℕ}(hk:2<(k:ℝ))(i j:Idx):
 (∫u:E4,ProcaSource.moment k i j u)=eta i j*π^2/(2*(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)):=by
 by_cases e:i=j
 · subst j;rw [ProcaSource.diag_mass hk];simp [eta]
 · rw [ProcaSource.offdiag k e];simp [eta,e]
theorem original_mass{k:ℕ}(hk:2<(k:ℝ))(i j a b:Idx):
 (∫u:E4,profile k i j a b u)=antiId i j a b:=by
 unfold profile
 simp_rw [expanded]
 rw [integral_const_mul,integral_sub ((scalarL1 k hk).const_mul _) ((moment_mixL1 hk i j a b).const_mul _),
     integral_const_mul,integral_const_mul,radial_mass k hk]
 have A:Integrable (fun u=>eta i a*ProcaSource.moment k j b u):=(ProcaSource.momentL1 hk _ _).const_mul _
 have B:Integrable (fun u=>eta j b*ProcaSource.moment k i a u):=(ProcaSource.momentL1 hk _ _).const_mul _
 have C:Integrable (fun u=>eta i b*ProcaSource.moment k j a u):=(ProcaSource.momentL1 hk _ _).const_mul _
 have D:Integrable (fun u=>eta j a*ProcaSource.moment k i b u):=(ProcaSource.momentL1 hk _ _).const_mul _
 have HD:=integral_sub ((A.add B).sub C) D
 have HC:=integral_sub (A.add B) C
 have HB:=integral_add A B
 change (∫u:E4,eta i a*ProcaSource.moment k j b u+eta j b*ProcaSource.moment k i a u-eta i b*ProcaSource.moment k j a u-eta j a*ProcaSource.moment k i b u)=_ at HD
 change (∫u:E4,eta i a*ProcaSource.moment k j b u+eta j b*ProcaSource.moment k i a u-eta i b*ProcaSource.moment k j a u)=_ at HC
 change (∫u:E4,eta i a*ProcaSource.moment k j b u+eta j b*ProcaSource.moment k i a u)=_ at HB
 rw [HD]
 simp only [Pi.sub_apply,Pi.add_apply] at HD HC HB ⊢
 rw [HC,HB]
 simp_rw [integral_const_mul,moment_all hk]
 unfold antiId normC
 have H:0<(k:ℝ):=by linarith
 have H1:0<(k:ℝ)-1:=by linarith
 have H2:0<(k:ℝ)-2:=by linarith
 field_simp [H.ne',H1.ne',H2.ne',pi_ne_zero] <;>ring
end AdS5CFT4.Protected.Witten.TwoFormSource
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.original_mass
