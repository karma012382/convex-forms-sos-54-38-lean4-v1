import Octic.Base
set_option genInjectivity false
set_option genCtorIdx false
namespace Octic
open Quartic

theorem curl45
    (a400 a310 a301 a220 a211 a202 a130 a121 a112 a103 a040 a031 a022 a013 a004 : Int)
    (b400 b310 b301 b220 b211 b202 b130 b121 b112 b103 b040 b031 b022 b013 b004 : Int)
    (c400 c310 c301 c220 c211 c202 c130 c121 c112 c103 c040 c031 c022 c013 c004 : Int)
    (h500 : a400 = 0)
    (h410 : a310 + b400 = 0)
    (h401 : a301 + c400 = 0)
    (h320 : a220 + b310 = 0)
    (h311 : a211 + b301 + c310 = 0)
    (h302 : a202 + c301 = 0)
    (h230 : a130 + b220 = 0)
    (h221 : a121 + b211 + c220 = 0)
    (h212 : a112 + b202 + c211 = 0)
    (h203 : a103 + c202 = 0)
    (h140 : a040 + b130 = 0)
    (h131 : a031 + b121 + c130 = 0)
    (h122 : a022 + b112 + c121 = 0)
    (h113 : a013 + b103 + c112 = 0)
    (h104 : a004 + c103 = 0)
    (h050 : b040 = 0)
    (h041 : b031 + c040 = 0)
    (h032 : b022 + c031 = 0)
    (h023 : b013 + c022 = 0)
    (h014 : b004 + c013 = 0)
    (h005 : c004 = 0)
    :
    0 - 0 = 5 * a400 ∧
    -(4 * b400 - 1 * a310) - 0 = 5 * a310 ∧
    0 - -(1 * a301 - 4 * c400) = 5 * a301 ∧
    -(3 * b310 - 2 * a220) - 0 = 5 * a220 ∧
    -(3 * b301 - 1 * a211) - -(1 * a211 - 3 * c310) = 5 * a211 ∧
    0 - -(2 * a202 - 3 * c301) = 5 * a202 ∧
    -(2 * b220 - 3 * a130) - 0 = 5 * a130 ∧
    -(2 * b211 - 2 * a121) - -(1 * a121 - 2 * c220) = 5 * a121 ∧
    -(2 * b202 - 1 * a112) - -(2 * a112 - 2 * c211) = 5 * a112 ∧
    0 - -(3 * a103 - 2 * c202) = 5 * a103 ∧
    -(1 * b130 - 4 * a040) - 0 = 5 * a040 ∧
    -(1 * b121 - 3 * a031) - -(1 * a031 - 1 * c130) = 5 * a031 ∧
    -(1 * b112 - 2 * a022) - -(2 * a022 - 1 * c121) = 5 * a022 ∧
    -(1 * b103 - 1 * a013) - -(3 * a013 - 1 * c112) = 5 * a013 ∧
    0 - -(4 * a004 - 1 * c103) = 5 * a004 ∧
    0 - -(4 * b400 - 1 * a310) = 5 * b400 ∧
    0 - -(3 * b310 - 2 * a220) = 5 * b310 ∧
    -(1 * c310 - 1 * b301) - -(3 * b301 - 1 * a211) = 5 * b301 ∧
    0 - -(2 * b220 - 3 * a130) = 5 * b220 ∧
    -(2 * c220 - 1 * b211) - -(2 * b211 - 2 * a121) = 5 * b211 ∧
    -(1 * c211 - 2 * b202) - -(2 * b202 - 1 * a112) = 5 * b202 ∧
    0 - -(1 * b130 - 4 * a040) = 5 * b130 ∧
    -(3 * c130 - 1 * b121) - -(1 * b121 - 3 * a031) = 5 * b121 ∧
    -(2 * c121 - 2 * b112) - -(1 * b112 - 2 * a022) = 5 * b112 ∧
    -(1 * c112 - 3 * b103) - -(1 * b103 - 1 * a013) = 5 * b103 ∧
    0 - 0 = 5 * b040 ∧
    -(4 * c040 - 1 * b031) - 0 = 5 * b031 ∧
    -(3 * c031 - 2 * b022) - 0 = 5 * b022 ∧
    -(2 * c022 - 3 * b013) - 0 = 5 * b013 ∧
    -(1 * c013 - 4 * b004) - 0 = 5 * b004 ∧
    -(1 * a301 - 4 * c400) - 0 = 5 * c400 ∧
    -(1 * a211 - 3 * c310) - -(1 * c310 - 1 * b301) = 5 * c310 ∧
    -(2 * a202 - 3 * c301) - 0 = 5 * c301 ∧
    -(1 * a121 - 2 * c220) - -(2 * c220 - 1 * b211) = 5 * c220 ∧
    -(2 * a112 - 2 * c211) - -(1 * c211 - 2 * b202) = 5 * c211 ∧
    -(3 * a103 - 2 * c202) - 0 = 5 * c202 ∧
    -(1 * a031 - 1 * c130) - -(3 * c130 - 1 * b121) = 5 * c130 ∧
    -(2 * a022 - 1 * c121) - -(2 * c121 - 2 * b112) = 5 * c121 ∧
    -(3 * a013 - 1 * c112) - -(1 * c112 - 3 * b103) = 5 * c112 ∧
    -(4 * a004 - 1 * c103) - 0 = 5 * c103 ∧
    0 - -(4 * c040 - 1 * b031) = 5 * c040 ∧
    0 - -(3 * c031 - 2 * b022) = 5 * c031 ∧
    0 - -(2 * c022 - 3 * b013) = 5 * c022 ∧
    0 - -(1 * c013 - 4 * b004) = 5 * c013 ∧
    0 - 0 = 5 * c004 :=
  ⟨ExactArithmetic.lc1 h500 (-5) (by zr [a400]),
   ExactArithmetic.lc1 h410 (-4) (by zr [a310, b400]),
   ExactArithmetic.lc1 h401 (-4) (by zr [a301, c400]),
   ExactArithmetic.lc1 h320 (-3) (by zr [a220, b310]),
   ExactArithmetic.lc1 h311 (-3) (by zr [a211, b301, c310]),
   ExactArithmetic.lc1 h302 (-3) (by zr [a202, c301]),
   ExactArithmetic.lc1 h230 (-2) (by zr [a130, b220]),
   ExactArithmetic.lc1 h221 (-2) (by zr [a121, b211, c220]),
   ExactArithmetic.lc1 h212 (-2) (by zr [a112, b202, c211]),
   ExactArithmetic.lc1 h203 (-2) (by zr [a103, c202]),
   ExactArithmetic.lc1 h140 (-1) (by zr [a040, b130]),
   ExactArithmetic.lc1 h131 (-1) (by zr [a031, b121, c130]),
   ExactArithmetic.lc1 h122 (-1) (by zr [a022, b112, c121]),
   ExactArithmetic.lc1 h113 (-1) (by zr [a013, b103, c112]),
   ExactArithmetic.lc1 h104 (-1) (by zr [a004, c103]),
   ExactArithmetic.lc1 h410 (-1) (by zr [b400, a310]),
   ExactArithmetic.lc1 h320 (-2) (by zr [b310, a220]),
   ExactArithmetic.lc1 h311 (-1) (by zr [b301, c310, a211]),
   ExactArithmetic.lc1 h230 (-3) (by zr [b220, a130]),
   ExactArithmetic.lc1 h221 (-2) (by zr [b211, c220, a121]),
   ExactArithmetic.lc1 h212 (-1) (by zr [b202, c211, a112]),
   ExactArithmetic.lc1 h140 (-4) (by zr [b130, a040]),
   ExactArithmetic.lc1 h131 (-3) (by zr [b121, c130, a031]),
   ExactArithmetic.lc1 h122 (-2) (by zr [b112, c121, a022]),
   ExactArithmetic.lc1 h113 (-1) (by zr [b103, c112, a013]),
   ExactArithmetic.lc1 h050 (-5) (by zr [b040]),
   ExactArithmetic.lc1 h041 (-4) (by zr [b031, c040]),
   ExactArithmetic.lc1 h032 (-3) (by zr [b022, c031]),
   ExactArithmetic.lc1 h023 (-2) (by zr [b013, c022]),
   ExactArithmetic.lc1 h014 (-1) (by zr [b004, c013]),
   ExactArithmetic.lc1 h401 (-1) (by zr [c400, a301]),
   ExactArithmetic.lc1 h311 (-1) (by zr [c310, a211, b301]),
   ExactArithmetic.lc1 h302 (-2) (by zr [c301, a202]),
   ExactArithmetic.lc1 h221 (-1) (by zr [c220, a121, b211]),
   ExactArithmetic.lc1 h212 (-2) (by zr [c211, a112, b202]),
   ExactArithmetic.lc1 h203 (-3) (by zr [c202, a103]),
   ExactArithmetic.lc1 h131 (-1) (by zr [c130, a031, b121]),
   ExactArithmetic.lc1 h122 (-2) (by zr [c121, a022, b112]),
   ExactArithmetic.lc1 h113 (-3) (by zr [c112, a013, b103]),
   ExactArithmetic.lc1 h104 (-4) (by zr [c103, a004]),
   ExactArithmetic.lc1 h041 (-1) (by zr [c040, b031]),
   ExactArithmetic.lc1 h032 (-2) (by zr [c031, b022]),
   ExactArithmetic.lc1 h023 (-3) (by zr [c022, b013]),
   ExactArithmetic.lc1 h014 (-4) (by zr [c013, b004]),
   ExactArithmetic.lc1 h005 (-5) (by zr [c004])⟩

end Octic
