import AdS5CFT4.SUSY.SchurKillingAdSConnection
/-! The AdS5 Killing-spinor bilinear is a genuine Killing covector on
the physical Poincare patch. Includes both conformal and Poincare
branches of the actual wave; distinguish the checked geometric
bosonic field from a quantum supercharge anticommutator. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
open SpinBilinear

def wavePath(a b:V4)(x:Boundary)(z:ℝ)(i:Fin 5)(t:ℝ):V4:=
 Fin.lastCases (wave a b x (z+t)) (fun j=>wave a b (x+t • eaxis j) z) i
def waveDir(a b:V4)(x:Boundary)(z:ℝ)(i:Fin 5):V4:=
 Fin.lastCases (dRad a b x z) (fun j:Fin 4=> (z^(-1/2:ℝ):ℝ) • (gLower j.castSucc *ᵥ a)) i
lemma path_base(a b:V4)(x:Boundary)(z:ℝ)(i:Fin 5):wavePath a b x z i 0=wave a b x z:=by
 refine Fin.lastCases ?_ (fun j=>?_) i
 · rw [wavePath,Fin.lastCases_last,add_zero]
 · rw [wavePath,Fin.lastCases_castSucc];simp
lemma wave_path_derivative(a b:V4)(x:Boundary){z:ℝ}(hz:0<z)(i:Fin 5):
 HasDerivAt (wavePath a b x z i) (waveDir a b x z i) 0:=by
 refine Fin.lastCases ?_ (fun j=>?_) i
 · rw [waveDir,Fin.lastCases_last]
   have F:wavePath a b x z (Fin.last 4)=(fun t:ℝ=>wave a b x (z+t)):=by
    funext t;rw [wavePath,Fin.lastCases_last]
   rw [F]
   have H:HasDerivAt (fun t:ℝ=>z+t) 1 0:=(hasDerivAt_id' 0).const_add z
   have D(q:ℝ):HasDerivAt (fun t:ℝ=>(z+t)^q) (q*z^(q-1)) 0:=by
    have NE:(z+(0:ℝ))≠0:=by simpa using hz.ne'
    simpa only [one_mul,add_zero] using H.rpow_const (p:=q) (Or.inl NE)
   unfold wave dRad
   exact ((D (1/2)).smul_const a).add ((D (-1/2)).smul_const (b+bx x a))
 · rw [waveDir,Fin.lastCases_castSucc]
   have F:wavePath a b x z j.castSucc=(fun t:ℝ=>wave a b (x+t • eaxis j) z):=by
    funext t;rw [wavePath,Fin.lastCases_castSucc]
   rw [F]
   exact actual_boundary_derivative a b x z j
lemma wave_phys_real(a b:V4)(x:Boundary){L z:ℝ}(hL:0<L)(hz:0<z)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b)(i:Fin 5):
 aJet L z i (wave a b x z) (waveDir a b x z i)=
 (1/(2*L):ℝ) • (gLower i *ᵥ wave a b x z):=by
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 push_cast
 refine Fin.lastCases ?_ (fun j=>?_) i
 · rw [waveDir,Fin.lastCases_last]
   simpa [rid] using radial_phys a b x hL hz ha hb
 · simpa [waveDir] using boundary_phys a b x hL hz j ha hb

def rawField(a b c d:V4)(x:Boundary)(z:ℝ)(j:Fin 5):ℂ:=
 aCurrent (wave a b x z) (wave c d x z) j
def pathField(a b c d:V4)(x:Boundary)(z:ℝ)(i j:Fin 5)(t:ℝ):ℂ:=
 aCurrent (wavePath a b x z i t) (wavePath c d x z i t) j
lemma pathField_derivative(a b c d:V4)(x:Boundary){z:ℝ}(hz:0<z)(i j:Fin 5):
 HasDerivAt (pathField a b c d x z i j)
 (aCurrent (waveDir a b x z i) (wave c d x z) j+
  aCurrent (wave a b x z) (waveDir c d x z i) j) 0:=by
 unfold pathField aCurrent
 have H:=pair_derivative (wave_path_derivative a b x hz i)
                         (wave_path_derivative c d x hz i) (diracH*gLower j)
 simpa [path_base] using H
/-- Actual complex covector frame derivative with the previously
verified torsion-free physical Lorentz connection. -/
def actualCov(a b c d:V4)(x:Boundary)(z:ℝ)(i j:Fin 5):ℂ:=
 deriv (pathField a b c d x z i j) 0-
 ∑k:Fin 5,(omMixed z i k j:ℂ)*rawField a b c d x z k
theorem frame_read(a b c d:V4)(x:Boundary){z:ℝ}(hz:0<z)(i j:Fin 5):
 actualCov a b c d x z i j=
 frameCurrentJet z i j (wave a b x z) (wave c d x z)
    (waveDir a b x z i) (waveDir c d x z i):=by
 rw [actualCov,(pathField_derivative a b c d x hz i j).deriv]
 rfl
theorem complex_killing(a b c d:V4)(x:Boundary){L z:ℝ}(hL:0<L)(hz:0<z)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b)
 (hc:rGamma *ᵥ c=c)(hd:rGamma *ᵥ d= -d)(i j:Fin 5):
 actualCov a b c d x z i j+actualCov a b c d x z j i=0:=by
 have A(k l:Fin 5):((z/L:ℝ):ℂ)*actualCov a b c d x z k l=
  aCurrent ((1/(2*L):ℝ) • (gLower k *ᵥ wave a b x z)) (wave c d x z) l+
  aCurrent (wave a b x z) ((1/(2*L):ℝ) • (gLower k *ᵥ wave c d x z)) l:=by
   rw [frame_read a b c d x hz,←actual_vector_jet,
       wave_phys_real a b x hL hz ha hb,wave_phys_real c d x hL hz hc hd]
 have E:((z/L:ℝ):ℂ)≠0:=by exact_mod_cast (div_ne_zero hz.ne' hL.ne')
 have T:((z/L:ℝ):ℂ)*(actualCov a b c d x z i j+actualCov a b c d x z j i)=0:=by
  rw [mul_add,A,A]
  exact symmetric_spinKSE (wave a b x z) (wave c d x z) (1/(2*L)) i j
 exact (mul_eq_zero.mp T).resolve_left E
/-- Real physical convention: -i times H γ_lower bilinear makes
the coincident spinor time readout positive. -/
def realField(a b c d:V4)(x:Boundary)(z:ℝ)(j:Fin 5):ℝ:=
 (-Complex.I*rawField a b c d x z j).re
def realPathField(a b c d:V4)(x:Boundary)(z:ℝ)(i j:Fin 5)(t:ℝ):ℝ:=
 (-Complex.I*pathField a b c d x z i j t).re
lemma real_deriv(a b c d:V4)(x:Boundary){z:ℝ}(hz:0<z)(i j:Fin 5):
 deriv (realPathField a b c d x z i j) 0=
 (-Complex.I*deriv (pathField a b c d x z i j) 0).re:=by
 have H:=pathField_derivative a b c d x hz i j
 let B:=aCurrent (waveDir a b x z i) (wave c d x z) j+
         aCurrent (wave a b x z) (waveDir c d x z i) j
 have E:HasDerivAt (realPathField a b c d x z i j) (-Complex.I*B).re 0:=by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (H.const_mul (-Complex.I))
 rw [E.deriv,H.deriv]
def physicalCov(a b c d:V4)(x:Boundary)(z:ℝ)(i j:Fin 5):ℝ:=
 deriv (realPathField a b c d x z i j) 0-
 ∑k:Fin 5,omMixed z i k j*realField a b c d x z k
lemma physical_read(a b c d:V4)(x:Boundary){z:ℝ}(hz:0<z)(i j:Fin 5):
 physicalCov a b c d x z i j=(-Complex.I*actualCov a b c d x z i j).re:=by
 rw [physicalCov,real_deriv _ _ _ _ _ hz]
 unfold realField actualCov
 rw [mul_sub,Complex.sub_re,Finset.mul_sum,Complex.re_sum]
 apply congrArg (fun t:ℝ=>(-Complex.I*deriv (pathField a b c d x z i j) 0).re-t)
 apply Finset.sum_congr rfl;intro k hk
 rw [show -Complex.I*((omMixed z i k j:ℂ)*rawField a b c d x z k)=
     (omMixed z i k j:ℂ)*(-Complex.I*rawField a b c d x z k) by ring]
 have R:((omMixed z i k j:ℂ)*(-Complex.I*rawField a b c d x z k)).re=
  omMixed z i k j*(-Complex.I*rawField a b c d x z k).re:=by
   rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 exact R.symm
theorem physical_killing(a b c d:V4)(x:Boundary){L z:ℝ}(hL:0<L)(hz:0<z)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b)
 (hc:rGamma *ᵥ c=c)(hd:rGamma *ᵥ d= -d)(i j:Fin 5):
 physicalCov a b c d x z i j+physicalCov a b c d x z j i=0:=by
 rw [physical_read _ _ _ _ _ hz,physical_read _ _ _ _ _ hz,←Complex.add_re,←mul_add,
     complex_killing a b c d x hL hz ha hb hc hd,mul_zero,Complex.zero_re]
#print axioms pathField_derivative
#print axioms complex_killing
#print axioms physical_killing
end AdS5CFT4.SUSY.IIBSpin
