import HeZhangSphere.Branch600
import HeZhangSphere.Branch411
import HeZhangSphere.Takeover330CompleteFinal
import HeZhangSphere.RotationFaceNumbers
import HeZhangSphere.Assembly222Complete

namespace HeZhang.FacialMap.Sphere

/-- The original complete-forcing, Clar, and Fries extrema agree in
every finite simple cubic three-connected spherical map with square or
hexagonal faces. -/
theorem he_zhang_all_classes : AllClasses := by
  intro n G
  obtain ⟨A,B,C,part,ac,bc,cc,ab,cb⟩ := ordered_classes G
  apply original_extrema_of_construction part ac bc cc ab cb
  rcases ordered_face_quotas G A B C part ac bc cc ab cb with
    ⟨qa,qb,qc,_⟩|⟨qa,qb,qc,_⟩|⟨qa,qb,qc,_⟩|⟨qa,qb,qc,_⟩
  · exact Branch222.complete part ac bc cc qa qb qc
  · exact Branch330.complete part ac bc cc qa qb qc
  · exact Branch411.complete part ac bc cc qa qb qc
  · exact Branch600.complete part ac bc cc qa qb qc

end HeZhang.FacialMap.Sphere

namespace HeZhang.FacialMap.GraphModel

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The equality on the given finite simple graph with its own oriented
facial polygons and the original numerical definitions. -/
theorem he_zhang_original (P : PlaneInput H) :
    completeForcingNumber P = clarNumber P + friesNumber P := by
  obtain ⟨k,a,b,hk,ha,hb,eq⟩ :=
    Sphere.he_zhang_all_classes _ (toMap P (Fintype.equivFin V))
  obtain ⟨ck,ca,cb⟩ := numbers_of_map_extrema P hk ha hb
  rwa [ck,ca,cb]

theorem RotationPlaneInput.he_zhang_original (P : RotationPlaneInput H) :
    completeForcingNumber P.toPlaneInput = clarNumber P.toPlaneInput + friesNumber P.toPlaneInput :=
  GraphModel.he_zhang_original P.toPlaneInput

theorem WalkPlaneInput.he_zhang_original (P : WalkPlaneInput H) :
    completeForcingNumber P.toPlaneInput = clarNumber P.toPlaneInput + friesNumber P.toPlaneInput := by
  obtain ⟨forcing,clar,fries⟩ := P.rotation_recovery_preserves_numbers
  have eq := RotationPlaneInput.he_zhang_original P.toRotationPlaneInput
  rwa [forcing,clar,fries] at eq

end HeZhang.FacialMap.GraphModel

#print axioms HeZhang.FacialMap.Sphere.he_zhang_all_classes
#print axioms HeZhang.FacialMap.GraphModel.he_zhang_original
#print axioms HeZhang.FacialMap.GraphModel.WalkPlaneInput.he_zhang_original
#print axioms HeZhang.FacialMap.GraphModel.RotationPlaneInput.he_zhang_original
