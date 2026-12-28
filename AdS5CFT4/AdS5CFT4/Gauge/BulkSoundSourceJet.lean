import AdS5CFT4.Gauge.BulkSoundGreen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Physical nonnormalizable sound source in the D3 exterior

The first logarithmic term is forced by the four-dimensional indicial
resonance. A single u³log u subtraction cancels the residual log in the
continuous Banach forcing. No cut-off choice changes the pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Real Set Filter
open ShearVolterra (Seg)
def aa (c q : ℂ) := q^2*(c^2-1)
def bb (c q : ℂ) := -(aa c q)^2/2
def dd (c q : ℂ) := (aa c q)^3/6
def rawS (c q u l : ℂ) := 1+aa c q*u+bb c q*u^2*l+dd c q*u^3*l
def rawS1 (c q u l : ℂ) := aa c q+bb c q*(2*u*l+u)+dd c q*(3*u^2*l+u^2)
def rawS2 (c q u l : ℂ) := bb c q*(2*l+3)+dd c q*(6*u*l+5*u)
def source (c q : ℂ) (t : ℝ) := rawS c q t (Real.log t)
def sourceD (c q : ℂ) (t : ℝ) := rawS1 c q t (Real.log t)

def subC (c q u : ℂ) := (-4-4*I*c*q)*u+q^2*((3*c^4-2*c^2-1)+(c^2-1)*u+c^2*u^2)/(1+u)
def subB (c q u : ℂ) := 2*I*c*q*g c u-(3*c^2+2)+3*u^2
def subA (c u : ℂ) := 1-(3*c^2-3)-u^2

/-- The residual divided by u², written entirely with smooth u and the
continuous vector v=u log u. -/
def subR (c q u v : ℂ) :=
  (3*c^2-3)*(4*dd c q+aa c q*dd c q*v)+
  subA c u*(bb c q*(2*v+3*u)+dd c q*(6*u*v+5*u^2))+
  subB c q u*(aa c q+bb c q*(2*v+u)+dd c q*(3*u*v+u^2))+
  subC c q u*(1+aa c q*u+bb c q*u*v+dd c q*u^2*v)

theorem jet_residual {u : ℂ} (hp : 1+u≠0) (c q l : ℂ) :
    regular c q u (rawS c q u l) (rawS1 c q u l) (rawS2 c q u l)=u^2*subR c q u (u*l) := by
  have base : q^2*r c u/(1+u)= (3*c^2-3)*aa c q+
      u^2*(q^2*((3*c^4-2*c^2-1)+(c^2-1)*u+c^2*u^2)/(1+u)) := by
    field_simp [hp];unfold r aa;ring
  unfold regular;rw [base]
  unfold subR subC subB subA rawS rawS1 rawS2 n g f bb dd
  field_simp [hp];unfold aa;ring

theorem source_der {t : ℝ} (ht : 0<t) (c q : ℂ) :
    HasDerivAt (source c q) (sourceD c q t) t ∧
    HasDerivAt (sourceD c q) (rawS2 c q t (Real.log t)) t := by
  have x : HasDerivAt (fun s : ℝ=>(s:ℂ)) (1:ℂ) t := (hasDerivAt_id' t).ofReal_comp
  have l := (Real.hasDerivAt_log ht.ne').ofReal_comp
  have a:=x.const_mul (aa c q)
  have b:=((x.pow 2).const_mul (bb c q)).mul l
  have d:=((x.pow 3).const_mul (dd c q)).mul l
  constructor
  · apply (((a.const_add 1).add b).add d).congr_deriv
    unfold sourceD rawS1;simp only [Pi.pow_apply];push_cast;field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  · have v:=((x.const_mul 2).mul l).add x
    have w:=(((x.pow 2).const_mul 3).mul l).add (x.pow 2)
    apply (((v.const_mul (bb c q)).const_add (aa c q)).add (w.const_mul (dd c q))).congr_deriv
    unfold rawS2;simp only [Pi.pow_apply];push_cast;field_simp [Complex.ofReal_ne_zero.mpr ht.ne'];ring

def xlog : S := ⟨fun x=>((x:ℝ)*Real.log x:ℝ),Complex.continuous_ofReal.comp (Real.continuous_mul_log.comp continuous_subtypeVal)⟩

theorem source_unit (c q : ℂ) : source c q 0=1 := by simp [source,rawS]
#print axioms jet_residual
#print axioms source_der
end AdS5CFT4.Gauge.BulkSound
