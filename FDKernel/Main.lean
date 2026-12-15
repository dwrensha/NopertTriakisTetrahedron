module

public import FDKernel.All
public import Noperts.Triakis.FD.Corner

/-!
# The 11/20 triakis tetrahedron is not Rupert

The 54 root proofs are checked independently of the geometric argument.
-/

namespace Noperts.Triakis.FDK

public theorem triakis_not_rupert_fd : ¬ IsRupert exactVerts :=
  FD.not_rupert_of_fd allCertified FD.corner_good

end Noperts.Triakis.FDK

#print axioms Noperts.Triakis.FDK.triakis_not_rupert_fd
