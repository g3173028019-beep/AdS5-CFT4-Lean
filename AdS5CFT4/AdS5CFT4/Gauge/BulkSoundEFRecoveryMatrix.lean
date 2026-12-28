import AdS5CFT4.Gauge.BulkSoundEFSpaceRows
/-! Trace-free EF gauge: genuine spatial trace and mixed radial
Einstein constraints with the derivative of the scalar master
form a regular 3×3 recovery system. The determinant at the
physical horizon has no vanishing lapse factor. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Complex Matrix

def tracefree(a b c:ℂ):Jet:=⟨a,b,c,-c/2⟩
def trace(J:Jet):ℂ:=J.C+2*J.D
def data(J:Jet):Fin 3→ℂ:=![J.A,J.B,J.C]

theorem radial_trace {r:ℂ}(rn:r≠0)(s p:ℂ)(J U W:Jet):
    2*ein r s p J U W 1 1= -trace W-2*trace U/r:=by
  rw [rr_row rn];unfold radialTrace trace;ring

def masterEF(s p r:ℂ)(J:Jet):ℂ:=
  -2*p^2*J.A+4*s*p*J.B+(p^2*(1+1/r^4)-3*s^2)*J.C
def masterDerivative(s p r:ℂ)(J U:Jet):ℂ:=
  masterEF s p r U-4*p^2/r^5*J.C

def recoverMatrix(r s p:ℂ):Matrix (Fin 3) (Fin 3) ℂ:=
  ![![3*r^3,p*r^2,0],![p*r^2,-s*r^2,p*F r],
    ![-2*p^2,4*s*p,p^2*(1+1/r^4)-3*s^2]]

def recoverSource(r s p:ℂ)(J:Jet)(m:ℂ):Fin 3→ℂ:=
  ![-12*r^2*J.A-6*p*r*J.B-p^2*J.C,
    -3*p*r*J.A-p*s*J.C,m+4*p^2/r^5*J.C]

theorem actual_tracefree_constraint_rows {r:ℂ}(rn:r≠0)(s p a b c da db dc ea eb ec:ℂ):
    let J:=tracefree a b c;let U:=tracefree da db dc;let W:=tracefree ea eb ec
    (ein r s p J U W 2 2+2*ein r s p J U W 3 3=
      3*r^3*da+p*r^2*db+12*r^2*a+6*p*r*b+p^2*c) ∧
    (2*(ein r s p J U W 0 2+F r*ein r s p J U W 1 2)=
      p*r^2*da-s*r^2*db+p*F r*dc+3*p*r*a+p*s*c) ∧
    (2*(ein r s p J U W 0 0+F r*ein r s p J U W 1 0)=
      p*F r*db+(-p^2+3*r*s)*a+2*p*(s-2/r^3)*b):=by
  dsimp only
  rw [zz_row rn,xx_row rn,vz_row rn,rz_row rn,vv_row rn,rv_row rn]
  refine ⟨?_,?_,?_⟩ <;>simp [longLong,transverse,timeLong,radialLong,timeTime,radialTime,tracefree,F] <;>
    field_simp [rn] <;>ring

theorem actual_recovery_rows {r:ℂ}(rn:r≠0)(s p a b c da db dc ea eb ec m:ℂ)
    (sp:ein r s p (tracefree a b c) (tracefree da db dc) (tracefree ea eb ec) 2 2=0)
    (tr:ein r s p (tracefree a b c) (tracefree da db dc) (tracefree ea eb ec) 3 3=0)
    (vz:ein r s p (tracefree a b c) (tracefree da db dc) (tracefree ea eb ec) 0 2=0)
    (rz:ein r s p (tracefree a b c) (tracefree da db dc) (tracefree ea eb ec) 1 2=0)
    (d:masterDerivative s p r (tracefree a b c) (tracefree da db dc)=m):
    recoverMatrix r s p *ᵥ ![da,db,dc]=recoverSource r s p (tracefree a b c) m:=by
  obtain ⟨E,L,V⟩:=actual_tracefree_constraint_rows rn s p a b c da db dc ea eb ec
  rw [sp,tr] at E
  rw [vz,rz] at L
  ext i
  fin_cases i
  · norm_num [recoverMatrix,recoverSource,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,tracefree]
    linear_combination -E
  · norm_num [recoverMatrix,recoverSource,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,tracefree]
    linear_combination -L
  · norm_num [recoverMatrix,recoverSource,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,tracefree]
    unfold masterDerivative masterEF tracefree at d
    dsimp at d
    linear_combination d

theorem actual_recovery_det {r:ℂ}(rn:r≠0)(s p:ℂ):
    (recoverMatrix r s p).det=
      -3*p^4*r^4+p^4+3*p^2*s^2*r^4-15*p^2*s*r^5+9*p^2*s*r+9*s^3*r^5:=by
  rw [Matrix.det_fin_three]
  norm_num [recoverMatrix,F]
  field_simp [rn]
  ring

theorem actual_horizon_det(s p:ℂ):
    (recoverMatrix 1 s p).det= -(p^2+3*s)*(2*p^2-3*s^2):=by
  rw [actual_recovery_det (by norm_num)]
  ring

theorem nonsingular_horizon {s p:ℂ}(h:p^2+3*s≠0)(k:2*p^2-3*s^2≠0):
    (recoverMatrix 1 s p).det≠0:=by rw [actual_horizon_det];exact mul_ne_zero (neg_ne_zero.mpr h) k

#print axioms radial_trace
#print axioms actual_tracefree_constraint_rows
#print axioms actual_recovery_rows
#print axioms actual_horizon_det
end AdS5CFT4.Gauge.BulkSound.EF
